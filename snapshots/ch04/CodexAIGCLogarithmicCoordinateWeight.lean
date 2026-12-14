import CodexAIGCAnalyticCoordinateProductDivision

noncomputable section
set_option autoImplicit false

open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicCoordinateWeight

open AlternatingCoordinateExpansion

variable {d : ℕ}

def allowed (B : Finset (Fin d)) (m : ℕ) : Finset (Finset (Fin d)) :=
  B.powerset.filter fun K => K.card ≤ m

theorem mem_allowed {B K : Finset (Fin d)} {m : ℕ} :
    K ∈ allowed B m ↔ K ⊆ B ∧ K.card ≤ m := by
  simp only [allowed, Finset.mem_filter, Finset.mem_powerset]

/-- The coefficient of a logarithmic expression after clearing the
coordinate denominator, with at most m logarithmic indices in each summand. -/
def Expansion (B : Finset (Fin d)) (m : ℕ) (x : E d) (f : E d → ℂ) : Prop :=
  ∃ g : Finset (Fin d) → E d → ℂ,
    (∀ K ∈ allowed B m, AnalyticAt ℂ (g K) x) ∧
      ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) →
        (∏ i ∈ B, z i) * f z =
          ∑ K ∈ allowed B m, (∏ i ∈ B \ K, z i) * g K z

namespace Expansion

variable {B : Finset (Fin d)} {m : ℕ} {x : E d} {f g : E d → ℂ}

theorem of_analytic (B : Finset (Fin d)) (m : ℕ) (h : AnalyticAt ℂ f x) : Expansion B m x f := by
  refine ⟨fun K z => if K = ∅ then f z else 0, ?_, ?_⟩
  · intro K _
    by_cases hK : K = ∅
    · simpa only [if_pos hK] using h
    · simpa only [if_neg hK] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  · refine Filter.Eventually.of_forall (fun z _ => ?_)
    have hEmpty : (∅ : Finset (Fin d)) ∈ allowed B m :=
      mem_allowed.2 ⟨Finset.empty_subset _, by simp⟩
    rw [Finset.sum_eq_single_of_mem ∅ hEmpty]
    · simp
    · intro K _ hK
      simp only [if_neg hK, mul_zero]

theorem add (hf : Expansion B m x f) (hg : Expansion B m x g) :
    Expansion B m x (fun z => f z + g z) := by
  obtain ⟨a, ha, hfa⟩ := hf
  obtain ⟨b, hb, hgb⟩ := hg
  refine ⟨fun K z => a K z + b K z, fun K hK => (ha K hK).add (hb K hK), ?_⟩
  filter_upwards [hfa, hgb] with z hA hB hz
  rw [mul_add, hA hz, hB hz]
  simp only [mul_add, Finset.sum_add_distrib]

theorem scale (t : ℂ) (hf : Expansion B m x f) :
    Expansion B m x (fun z => t * f z) := by
  obtain ⟨a, ha, hfa⟩ := hf
  refine ⟨fun K z => t * a K z, fun K hK => analyticAt_const.mul (ha K hK), ?_⟩
  filter_upwards [hfa] with z hA hz
  calc
    _ = t * ((∏ i ∈ B, z i) * f z) := by ring
    _ = t * (∑ K ∈ allowed B m, (∏ i ∈ B \ K, z i) * a K z) :=
      congrArg (fun u : ℂ => t * u) (hA hz)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K _
      ring

theorem increase (hf : Expansion B m x f) : Expansion B (m+1) x f := by
  obtain ⟨a, ha, hfa⟩ := hf
  let b (K : Finset (Fin d)) (z : E d) := if K ∈ allowed B m then a K z else 0
  refine ⟨b, ?_, ?_⟩
  · intro K _
    by_cases hK : K ∈ allowed B m
    · simpa only [b, if_pos hK] using ha K hK
    · simpa only [b, if_neg hK] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  · have hle : allowed B m ⊆ allowed B (m+1) := fun K hK =>
      mem_allowed.2 ⟨(mem_allowed.1 hK).1, (mem_allowed.1 hK).2.trans (Nat.le_succ m)⟩
    filter_upwards [hfa] with z hA hz
    rw [hA hz]
    calc
      _ = ∑ K ∈ allowed B m, (∏ i ∈ B \ K, z i) * b K z := by
        apply Finset.sum_congr rfl
        intro K hK
        simp only [b, if_pos hK]
      _ = _ := Finset.sum_subset hle (fun K _ hK => by simp only [b, if_neg hK, mul_zero])

private theorem insert_allowed {j : Fin d} (hj : j ∉ B) {K : Finset (Fin d)}
    (hK : K ∈ allowed B m) : insert j K ∈ allowed (insert j B) (m+1) := by
  obtain ⟨hs, hc⟩ := mem_allowed.1 hK
  refine mem_allowed.2 ⟨Finset.insert_subset_insert j hs, ?_⟩
  rw [Finset.card_insert_of_notMem (fun h => hj (hs h))]
  omega

private theorem erase_allowed {j : Fin d} {K : Finset (Fin d)}
    (hK : K ∈ allowed (insert j B) (m+1)) (hjK : j ∈ K) :
    K.erase j ∈ allowed B m := by
  obtain ⟨hs, hc⟩ := mem_allowed.1 hK
  refine mem_allowed.2 ⟨?_, ?_⟩
  · intro i hi
    obtain ⟨hne, hk⟩ := Finset.mem_erase.1 hi
    exact (Finset.mem_insert.1 (hs hk)).resolve_left hne
  · rw [Finset.card_erase_of_mem hjK]
    omega

/-- Appending a new logarithmic coordinate divides the coefficient by that
coordinate and raises the permitted number of logarithmic factors by one. -/
theorem append {j : Fin d} (hj : j ∉ B) (hf : Expansion B m x f) :
    Expansion (insert j B) (m+1) x (fun z => (z j)⁻¹ * f z) := by
  obtain ⟨a, ha, hfa⟩ := hf
  let b (K : Finset (Fin d)) (z : E d) := if j ∈ K then a (K.erase j) z else 0
  let A := allowed B m
  let A' := allowed (insert j B) (m+1)
  let I := A.image (insert j)
  have hI : I ⊆ A' := by
    intro K hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hK
    exact insert_allowed hj hL
  have hinj : Set.InjOn (insert j : Finset (Fin d) → Finset (Fin d)) (A : Set (Finset (Fin d))) := by
    intro L hL N hN h
    have hl : j ∉ L := fun e => hj ((mem_allowed.1 hL).1 e)
    have hn : j ∉ N := fun e => hj ((mem_allowed.1 hN).1 e)
    have he := congrArg (fun K : Finset (Fin d) => K.erase j) h
    simpa [hl, hn] using he
  refine ⟨b, ?_, ?_⟩
  · intro K hK
    by_cases h : j ∈ K
    · simpa only [b, if_pos h] using ha _ (erase_allowed hK h)
    · simpa only [b, if_neg h] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  · filter_upwards [hfa] with z hA hz
    have hzj : z j ≠ 0 := hz j (Finset.mem_insert_self j B)
    have hzB : ∀ i ∈ B, z i ≠ 0 := fun i hi => hz i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ insert j B, z i) * ((z j)⁻¹ * f z) = (∏ i ∈ B, z i) * f z := by
      rw [Finset.prod_insert hj]
      calc
        _ = (z j * (z j)⁻¹) * ((∏ i ∈ B, z i) * f z) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hzj, one_mul]
    rw [hprod, hA hzB]
    let term (K : Finset (Fin d)) := (∏ i ∈ insert j B \ K, z i) * b K z
    change (∑ K ∈ A, (∏ i ∈ B \ K, z i) * a K z) = ∑ K ∈ A', term K
    calc
      _ = ∑ K ∈ A, term (insert j K) := by
        apply Finset.sum_congr rfl
        intro K hK
        have hn : j ∉ K := fun e => hj ((mem_allowed.1 hK).1 e)
        have he : insert j B \ insert j K = B \ K := by
          ext i
          by_cases h : i = j
          · subst i
            simp [hj]
          · simp [h]
        simp [term, b, he, hn]
      _ = ∑ K ∈ I, term K := (Finset.sum_image hinj).symm
      _ = ∑ K ∈ A', term K := Finset.sum_subset hI (by
        intro K hK hKI
        have hn : j ∉ K := by
          intro hjK
          apply hKI
          exact Finset.mem_image.2 ⟨K.erase j, erase_allowed hK hjK, Finset.insert_erase hjK⟩
        simp only [term, b, if_neg hn, mul_zero])

end Expansion

#print axioms Expansion.increase
#print axioms Expansion.append

end CodexAIGC.LogarithmicCoordinateWeight
