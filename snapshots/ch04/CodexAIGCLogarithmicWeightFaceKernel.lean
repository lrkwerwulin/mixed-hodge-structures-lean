import CodexAIGCLogarithmicWeightFaceGerms

noncomputable section
set_option autoImplicit false

open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicWeightFaceKernel

open AlternatingCoordinateExpansion LogarithmicCoordinateWeight LogarithmicWeightFaceGerms

variable {d : ℕ}

private theorem coordinate_ideal (J : Finset (Fin d)) {x : E d} {f : E d → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → f z = 0) :
    ∃ g : Fin d → E d → ℂ, (∀ i ∈ J, AnalyticAt ℂ (g i) x) ∧
      ∀ᶠ z in 𝓝 x, f z = ∑ i ∈ J, z i * g i z := by
  by_cases hx : ∀ i ∈ J, x i = 0
  · exact (AnalyticCoordinateFaceRestriction.vanishing_iff hx hf).1 h
  have he : ∃ i ∈ J, x i ≠ 0 := by
    by_contra! hn
    exact hx hn
  obtain ⟨i, hi, hxi⟩ := he
  have hc : AnalyticAt ℂ (fun z : E d => z i) x :=
    (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt x
  refine ⟨fun j z => if j = i then (z i)⁻¹ * f z else 0, ?_, ?_⟩
  · intro j _
    by_cases hj : j = i
    · have he : (fun z => if j = i then (z i)⁻¹ * f z else 0) =
          (fun z : E d => z i)⁻¹ * f := by
        funext z
        exact if_pos hj
      change AnalyticAt ℂ (fun z => if j = i then (z i)⁻¹ * f z else 0) x
      rw [he]
      exact (hc.inv hxi).mul hf
    · simpa only [if_neg hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  · filter_upwards [hc.continuousAt.eventually_ne hxi] with z hz
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [if_true]
      rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    · intro j _ hj
      simp only [if_neg hj, mul_zero]

private theorem product_erase (B J : Finset (Fin d)) (hJB : J ⊆ B)
    (z : E d) {i : Fin d} (hi : i ∈ J) :
    (∏ k ∈ B \ J, z k) * z i = ∏ k ∈ B \ J.erase i, z k := by
  have hset : B \ J.erase i = insert i (B \ J) := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hJB hi]
    · simp [h]
  rw [hset, Finset.prod_insert (fun h => (Finset.mem_sdiff.1 h).2 hi), mul_comm]

private theorem analyticAt_sum {ι : Type} (I : Finset ι) {x : E d} {a : ι → E d → ℂ}
    (ha : ∀ i ∈ I, AnalyticAt ℂ (a i) x) :
    AnalyticAt ℂ (fun z => ∑ i ∈ I, a i z) x := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  | @insert i I hi ih =>
    have he : (fun z : E d => ∑ j ∈ insert i I, a j z) =
        a i + fun z => ∑ j ∈ I, a j z := by
      funext z
      exact Finset.sum_insert hi
    rw [he]
    exact (ha i (Finset.mem_insert_self i I)).add (ih (fun j hj => ha j (Finset.mem_insert_of_mem hj)))

private theorem lower_monomial (B J : Finset (Fin d)) (m : ℕ) {x : E d} (hJB : J ⊆ B)
    (hJm : J.card ≤ m+1) {f : E d → ℂ} (hf : AnalyticAt ℂ f x)
    (h : J.card = m+1 → ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → f z = 0) :
    ∃ g : Finset (Fin d) → E d → ℂ, (∀ K ∈ allowed B m, AnalyticAt ℂ (g K) x) ∧
      (fun z => (∏ i ∈ B \ J, z i) * f z) =ᶠ[𝓝 x] numerator B (allowed B m) g := by
  by_cases hm : J.card ≤ m
  · let g (K : Finset (Fin d)) (z : E d) := if K = J then f z else 0
    have hJ : J ∈ allowed B m := mem_allowed.2 ⟨hJB, hm⟩
    refine ⟨g, ?_, Filter.Eventually.of_forall (fun z => ?_)⟩
    · intro K _
      by_cases hK : K = J
      · simpa only [g, if_pos hK] using hf
      · simpa only [g, if_neg hK] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
    · rw [numerator, Finset.sum_eq_single_of_mem J hJ]
      · simp only [g, if_pos rfl]
      · intro K _ hK
        simp only [g, if_neg hK, mul_zero]
  have hcard : J.card = m+1 := by omega
  obtain ⟨a, ha, he⟩ := coordinate_ideal J hf (h hcard)
  let g (K : Finset (Fin d)) (z : E d) := ∑ i ∈ J, if J.erase i = K then a i z else 0
  have hErase (i : Fin d) (hi : i ∈ J) : J.erase i ∈ allowed B m := by
    apply mem_allowed.2
    refine ⟨(Finset.erase_subset i J).trans hJB, ?_⟩
    rw [Finset.card_erase_of_mem hi, hcard]
    omega
  refine ⟨g, ?_, ?_⟩
  · intro K _
    apply analyticAt_sum
    intro i hi
    by_cases hK : J.erase i = K
    · simpa only [if_pos hK] using ha i hi
    · simpa only [if_neg hK] using (analyticAt_const : AnalyticAt ℂ (fun _ : E d => (0 : ℂ)) x)
  · filter_upwards [he] with z hz
    rw [hz, Finset.mul_sum, numerator]
    calc
      _ = ∑ i ∈ J, (∏ k ∈ B \ J.erase i, z k) * a i z := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← mul_assoc, product_erase B J hJB z hi]
      _ = ∑ i ∈ J, ∑ K ∈ allowed B m,
          (∏ k ∈ B \ K, z k) * (if J.erase i = K then a i z else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_eq_single_of_mem (J.erase i) (hErase i hi)]
        · simp only [if_true]
        · intro K _ hK
          simp only [if_neg (Ne.symm hK), mul_zero]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro K _
        exact (Finset.mul_sum _ _ _).symm

private theorem combine (B : Finset (Fin d)) (m : ℕ) (A : Finset (Finset (Fin d)))
    {x : E d} (a : Finset (Fin d) → E d → ℂ)
    (h : ∀ J ∈ A, ∃ g : Finset (Fin d) → E d → ℂ,
      (∀ K ∈ allowed B m, AnalyticAt ℂ (g K) x) ∧
      (fun z => (∏ i ∈ B \ J, z i) * a J z) =ᶠ[𝓝 x] numerator B (allowed B m) g) :
    ∃ g : Finset (Fin d) → E d → ℂ, (∀ K ∈ allowed B m, AnalyticAt ℂ (g K) x) ∧
      numerator B A a =ᶠ[𝓝 x] numerator B (allowed B m) g := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ _ => analyticAt_const, Filter.Eventually.of_forall (fun z => ?_)⟩
    simp [numerator]
  | @insert J A hJ ih =>
    obtain ⟨g, hg, he⟩ := h J (Finset.mem_insert_self J A)
    obtain ⟨b, hb, hE⟩ := ih (fun K hK => h K (Finset.mem_insert_of_mem hK))
    refine ⟨fun K z => g K z + b K z, fun K hK => (hg K hK).add (hb K hK), ?_⟩
    filter_upwards [he, hE] with z hz hEz
    change (∏ i ∈ B \ J, z i) * a J z = numerator B (allowed B m) g z at hz
    rw [show numerator B (insert J A) a z =
      (∏ i ∈ B \ J, z i) * a J z + numerator B A a z by simp [numerator, Finset.sum_insert hJ],
      hz, hEz]
    simp only [numerator, mul_add, Finset.sum_add_distrib]

/-- For a coefficient on a logarithmic coordinate tuple, the next lower
weight is exactly the kernel of restriction to every face of maximal weight. -/
theorem lower_iff (B : Finset (Fin d)) (m : ℕ) {x : E d}
    {f : E d → ℂ} {a : Finset (Fin d) → E d → ℂ}
    (ha : ∀ K ∈ allowed B (m+1), AnalyticAt ℂ (a K) x)
    (hf : ∀ᶠ z in 𝓝 x, (∀ i ∈ B, z i ≠ 0) →
      (∏ i ∈ B, z i) * f z = numerator B (allowed B (m+1)) a z) :
    Expansion B m x f ↔ ∀ J ⊆ B, J.card = m+1 →
      ∀ᶠ z in 𝓝 x, (∀ i ∈ J, z i = 0) → a J z = 0 := by
  constructor
  · intro h J hJB hJm
    exact face_zero_of_lower B J m hJB hJm ha hf h
  · intro h
    obtain ⟨g, hg, he⟩ := combine B m (allowed B (m+1)) a (by
      intro J hJ
      obtain ⟨hJB, hJm⟩ := mem_allowed.1 hJ
      exact lower_monomial B J m hJB hJm (ha J hJ) (h J hJB))
    refine ⟨g, hg, ?_⟩
    filter_upwards [hf, he] with z hF hE hz
    exact (hF hz).trans hE

#print axioms lower_iff

end CodexAIGC.LogarithmicWeightFaceKernel
