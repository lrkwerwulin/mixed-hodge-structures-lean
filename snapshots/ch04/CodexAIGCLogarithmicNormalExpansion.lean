import CodexAIGCLogarithmicNormalNumerator
import CodexAIGCLogarithmicWeightFaceKernel
import CodexAIGCAlternatingCoordinateWedgeCoefficient
import CodexAIGCLogarithmicNormalTangential
import CodexAIGCLogarithmicNormalSupport

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicNormalExpansion

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicFactorDerivative LogarithmicNormalNumerator LogarithmicNormalTuple
  LogarithmicCoordinateWeight LogarithmicWeightFaceGerms
  AnalyticCoordinateFaceRestriction

variable {d q : ℕ} {ι : Type} [Fintype ι]

private abbrev support {m : ℕ} (J : Fin m → Fin d) : Finset (Fin d) :=
  Finset.univ.image J

private theorem regular_analytic {a : E d → Form d q} {x : E d} (ha : AnalyticAt ℂ a x) :
    ∀ (m : ℕ) (J : Fin m → Fin d), AnalyticAt ℂ (fun z => appendRegular (a z) m J) x := by
  intro m
  induction m with
  | zero => intro J; exact ha
  | succ m ih =>
    intro J
    let b (z : E d) := appendRegular (a z) m (Fin.init J)
    let v := RightWedgeAlternatize.one (ContinuousLinearMap.proj (J (Fin.last m)) : E d →L[ℂ] ℂ)
    exact (ComplexAlternatingWedge.analyticAt _ _ (b x, v)).comp₂
      (ih (Fin.init J)) analyticAt_const

/-- The sum of the actual normal wedges with a fixed number of ordered
logarithmic factors. -/
def sum {m : ℕ} (N : ι → Fin m → Fin d) (a : ι → E d → Form d q) (z : E d) :
    Form d (q+m) :=
  ∑ i : ι, append (a i) m (N i) z

private def coeff {m : ℕ} (N : ι → Fin m → Fin d) (a : ι → E d → Form d q)
    (v : Fin (q+m) → E d) (K : Finset (Fin d)) (z : E d) : ℂ :=
  ∑ i : ι, if support (N i) = K then appendRegular (a i z) m (N i) v else 0

private theorem coeff_analytic {m : ℕ} (N : ι → Fin m → Fin d) (a : ι → E d → Form d q)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x) (v : Fin (q+m) → E d) (K : Finset (Fin d)) :
    AnalyticAt ℂ (coeff N a v K) x := by
  apply Finset.analyticAt_fun_sum
  intro i _
  by_cases hi : support (N i) = K
  · simp only [if_pos hi]
    let ev := ContinuousAlternatingMap.apply ℂ (E d) ℂ v
    exact AnalyticAt.comp (f := fun z => appendRegular (a i z) m (N i))
      (g := fun u => ev u) (ev.analyticAt (appendRegular (a i x) m (N i)))
      (regular_analytic (ha i) m (N i))
  · simp only [if_neg hi]
    exact analyticAt_const

private theorem support_card {m : ℕ} (J : Fin m → Fin d) (hJ : Function.Injective J) :
    (support J).card = m := by
  rw [Finset.card_image_of_injective _ hJ]
  simp

private theorem normalized {m : ℕ} (N : ι → Fin m → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (a : ι → E d → Form d q)
    (B : Finset (Fin d)) (hB : ∀ i, support (N i) ⊆ B)
    (v : Fin (q+m) → E d) (z : E d) (hz : ∀ i ∈ B, z i ≠ 0) :
    (∏ i ∈ B, z i) * sum N a z v = numerator B (allowed B m) (coeff N a v) z := by
  classical
  let P (K : Finset (Fin d)) : ℂ := ∏ j ∈ B \ K, z j
  let b (i : ι) : ℂ := appendRegular (a i z) m (N i) v
  have hA (i : ι) : support (N i) ∈ allowed B m :=
    mem_allowed.2 ⟨hB i, (support_card _ (hN i)).le⟩
  rw [sum, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
  calc
    _ = ∑ i : ι, P (support (N i)) * b i := by
      apply Finset.sum_congr rfl
      intro i _
      have h (j : Fin m) : z (N i j) ≠ 0 := hz _ (hB i (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      rw [← smul_eq_mul, ← ContinuousAlternatingMap.smul_apply,
        clear_within (a i) z m (N i) (hN i) B (hB i) h]
      rfl
    _ = _ := by
      simp only [numerator, coeff, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single_of_mem (support (N i)) (hA i)]
      · simp [P, b]
      · intro K _ hk
        rw [if_neg (Ne.symm hk), mul_zero]

private theorem coeff_at {m : ℕ} (N : ι → Fin m → Fin d) (a : ι → E d → Form d q)
    (hdist : Function.Injective fun i => support (N i)) (i : ι)
    (v : Fin (q+m) → E d) (z : E d) :
    coeff N a v (support (N i)) z = appendRegular (a i z) m (N i) v := by
  classical
  rw [coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ hj
    exact if_neg (fun he => hj (hdist he))

private theorem tangent_value {m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hdist : Function.Injective fun i => support (N i))
    (a : ι → E d → Form d q) (B : Finset (Fin d)) (hB : ∀ i, support (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hlow : ∀ v : Fin (q+(m+1)) → E d, Expansion B m x (fun z => sum N a z v))
    (i : ι) (v : Fin q → E d) (hv : ∀ r j, v r (N i j) = 0) :
    ∀ᶠ z in 𝓝 x, (∀ j ∈ support (N i), z j = 0) → a i z v = 0 := by
  let w := extendTuple v (m+1) (N i)
  have h := face_zero_of_lower B (support (N i)) m (hB i) (support_card _ (hN i))
    (fun K _ => coeff_analytic N a ha w K)
    (Filter.Eventually.of_forall (fun z => normalized N hN a B hB w z))
    (hlow w)
  filter_upwards [h] with z hz hface
  have hval := hz hface
  rw [coeff_at N a hdist i w z] at hval
  exact (regular_evaluate (a i z) v (m+1) (N i) (hN i) hv).symm.trans hval

/-- A pure normal sum lying in the next lower weight has zero tangential
coefficient on every actual normal face. The finite coordinate expansion
gives equality of alternating forms on one neighborhood of the center. -/
theorem tangential_zero_of_lower {m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hdist : Function.Injective fun i => support (N i))
    (a : ι → E d → Form d q) (B : Finset (Fin d)) (hB : ∀ i, support (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hlow : ∀ v : Fin (q+(m+1)) → E d, Expansion B m x (fun z => sum N a z v))
    (i : ι) :
    ∀ᶠ z in 𝓝 x, (∀ j ∈ support (N i), z j = 0) →
      (a i z).compContinuousLinearMap (project (support (N i))) = 0 := by
  let K := support (N i)
  let P := project K
  let S := SortedIndex d q
  have hP (k : Fin d) (hk : k ∈ K) (u : E d) : P u k = 0 := by
    change project K u k = 0
    rw [project_apply, if_pos hk]
  have h : ∀ᶠ z in 𝓝 x, ∀ J : S, (∀ j ∈ K, z j = 0) →
      a i z (P ∘ coordinateTuple J.val) = 0 :=
    Filter.eventually_all.2 (fun J => tangent_value N hN hdist a B hB ha hlow i
      (P ∘ coordinateTuple J.val)
      (fun r j => hP (N i j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) (coordinateTuple J.val r)))
  filter_upwards [h] with z hz hface
  let t : Form d q := (a i z).compContinuousLinearMap P
  change t = 0
  apply ContinuousAlternatingMap.ext
  intro v
  have he := sorted_expansion t.toAlternatingMap v
  change t v = ∑ J : S, t (coordinateTuple J.val) * Matrix.det (fun r s => v s (J.val r)) at he
  rw [he]
  change (∑ J : S, t (coordinateTuple J.val) * _) = 0
  apply Finset.sum_eq_zero
  intro J _
  have hvalue : t (coordinateTuple J.val) = 0 := hz J hface
  rw [hvalue, zero_mul]

private theorem lower_on_coordinates {m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hdist : Function.Injective fun i => support (N i))
    (a : ι → E d → Form d q) (B : Finset (Fin d)) (hB : ∀ i, support (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hfaces : ∀ i : ι, ∀ᶠ z in 𝓝 x, (∀ j ∈ support (N i), z j = 0) →
      (a i z).compContinuousLinearMap (project (support (N i))) = 0)
    (J : Fin (q+(m+1)) → Fin d) (hJ : Function.Injective J) :
    Expansion B m x (fun z => sum N a z (coordinateTuple J)) := by
  let v := coordinateTuple J
  refine (LogarithmicWeightFaceKernel.lower_iff B m (fun K _ => coeff_analytic N a ha v K)
    (Filter.Eventually.of_forall (fun z => normalized N hN a B hB v z))).2 ?_
  intro K _ _
  by_cases hk : ∃ i, support (N i) = K
  · obtain ⟨i,rfl⟩ := hk
    filter_upwards [hfaces i] with z hz hK
    rw [coeff_at N a hdist i v z]
    exact LogarithmicNormalTangential.regular_zero (a i z) (N i) (hz hK) J hJ
  · refine Filter.Eventually.of_forall (fun z _ => ?_)
    rw [coeff]
    apply Finset.sum_eq_zero
    intro i _
    exact if_neg (fun h => hk ⟨i,h⟩)

/-- Vanishing on the normal faces gives the next lower weight on each
actual coordinate tuple. Terms whose normal coordinates are absent from
the tuple evaluate to zero. -/
theorem lower_at_tuple {m : ℕ} (N : ι → Fin (m+1) → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hdist : Function.Injective fun i => support (N i))
    (a : ι → E d → Form d q) (B : Finset (Fin d)) (hB : ∀ i, support (N i) ⊆ B)
    {x : E d} (ha : ∀ i, AnalyticAt ℂ (a i) x)
    (hfaces : ∀ i : ι, ∀ᶠ z in 𝓝 x, (∀ j ∈ support (N i), z j = 0) →
      (a i z).compContinuousLinearMap (project (support (N i))) = 0)
    (J : Fin (q+(m+1)) → Fin d) (hJ : Function.Injective J) :
    Expansion (B ∩ coordinateSet J) m x (fun z => sum N a z (coordinateTuple J)) := by
  classical
  let C := B ∩ coordinateSet J
  let I : Set ι := {i | support (N i) ⊆ C}
  let N' (i : I) := N i.val
  let a' (i : I) := a i.val
  have hdist' : Function.Injective fun i : I => support (N' i) :=
    fun _ _ h => Subtype.ext (hdist h)
  have he : (fun z => sum N a z (coordinateTuple J)) = fun z => sum N' a' z (coordinateTuple J) := by
    funext z
    simp only [sum, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr_set I (fun i => append (a i) (m+1) (N i) z (coordinateTuple J))
      (fun i => append (a' i) (m+1) (N' i) z (coordinateTuple J)) (fun _ _ => rfl) ?_
    intro i hi
    obtain ⟨j,hj,hC⟩ : ∃ j ∈ support (N i), j ∉ C := by
      by_contra! h
      exact hi h
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hj
    refine LogarithmicNormalSupport.coefficient_zero (a i) z (m+1) (N i) J hJ k ?_
    intro r hr
    exact hC (Finset.mem_inter.2 ⟨hB i hj,Finset.mem_image.2 ⟨r,Finset.mem_univ _,hr⟩⟩)
  rw [he]
  exact lower_on_coordinates N' (fun i => hN i.val) hdist' a' C (fun i => i.property)
    (fun i => ha i.val) (fun i => hfaces i.val) J hJ

#print axioms tangential_zero_of_lower
#print axioms lower_at_tuple

end CodexAIGC.LogarithmicNormalExpansion
