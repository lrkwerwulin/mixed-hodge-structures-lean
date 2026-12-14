import CodexAIGCContinuousTorusPeriods
import CodexAIGCContinuousTorusQuotient

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.ContinuousTorusCharacters

open ContinuousTorusQuotient

local notation "𝕋" => AddCircle (1 : ℝ)

variable {B ι : Type} [TopologicalSpace B] [PreconnectedSpace B] [Fintype ι]

private theorem sum_periods [DecidableEq ι] (W : (ι → ℤ) →+ ℤ) (k : ι → ℤ) :
    W k = ∑ i, W (Pi.single i (1 : ℤ)) * k i := by
  classical
  have hk : k = ∑ i, k i • Pi.single i (1 : ℤ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
  calc
    W k = W (∑ i, k i • Pi.single i (1 : ℤ)) := congrArg W hk
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul, mul_comm]
      simp only [Int.cast_id]

/-- A circle-valued function on a product of normal circles and a simply
connected parameter space is a character times a function with a real lift. -/
theorem decompose [SimplyConnectedSpace (B × (ι → ℝ))] [LocPathConnectedSpace (B × (ι → ℝ))]
    (f : C(B × (ι → 𝕋), 𝕋)) (z₀ : B × (ι → ℝ)) :
    ∃ (n : ι → ℤ) (g : C(B × (ι → 𝕋), ℝ)),
      ∀ y, f y = (g y : 𝕋) + ∑ i, n i • y.2 i := by
  classical
  obtain ⟨u, hu⟩ := exists_lift f z₀
  have hp (k : ι → ℤ) (z : B × (ι → ℝ)) :
      (u (z.1, fun i => z.2 i + (k i : ℝ)) : 𝕋) = (u z : 𝕋) := by
    rw [hu, hu]
    apply congrArg f
    exact ((projection_eq (z := z) (w := (z.1, fun i => z.2 i + (k i : ℝ)))).2
      ⟨rfl, k, fun _ => rfl⟩).symm
  let W := ContinuousTorusPeriods.winding u hp z₀
  let n (i : ι) := W (Pi.single i (1 : ℤ))
  let L (z : B × (ι → ℝ)) : ℝ := ∑ i, (n i : ℝ) * z.2 i
  have hL : Continuous L := continuous_finsetSum _ (fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_snd))
  let v : C(B × (ι → ℝ), ℝ) := ⟨fun z => u z - L z, u.continuous.sub hL⟩
  have hv (z w : B × (ι → ℝ)) (h : projection z = projection w) : v z = v w := by
    obtain ⟨hB, k, hw⟩ := projection_eq.1 h
    have he : (z.1, fun i => z.2 i + (k i : ℝ)) = w :=
      Prod.ext hB (funext fun i => (hw i).symm)
    have hd := ContinuousTorusPeriods.winding_apply u hp z₀ k z
    change (W k : ℝ) = u (z.1, fun i => z.2 i + (k i : ℝ)) - u z at hd
    rw [he, sum_periods W k] at hd
    push_cast at hd
    have hsum : L w = L z + ∑ i, (n i : ℝ) * (k i : ℝ) := by
      simp only [L, hw, mul_add, Finset.sum_add_distrib]
    change u z - L z = u w - L w
    rw [hsum]
    change (∑ i, (n i : ℝ) * (k i : ℝ)) = u w - u z at hd
    linarith
  let P : B × (ι → ℝ) → B × (ι → 𝕋) := projection
  have hP : IsOpenQuotientMap P := isOpenQuotientMap
  let s (y : B × (ι → 𝕋)) := (hP.surjective y).choose
  have hs (y : B × (ι → 𝕋)) : P (s y) = y := (hP.surjective y).choose_spec
  have hvs (z : B × (ι → ℝ)) : v (s (P z)) = v z := hv _ _ (hs (P z))
  have hcont : Continuous (v ∘ s) := by
    apply hP.continuous_comp_iff.1
    rw [show (v ∘ s) ∘ P = (v : B × (ι → ℝ) → ℝ) from funext hvs]
    exact v.continuous
  refine ⟨n, ⟨v ∘ s, hcont⟩, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hP.surjective y
  change f (projection z) = (v (s (P z)) : 𝕋) + ∑ i, n i • (z.2 i : 𝕋)
  rw [← hu z, hvs]
  have hchar : (L z : 𝕋) = ∑ i, n i • (z.2 i : 𝕋) := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (∑ i, (n i : ℝ) * z.2 i) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (((n i : ℝ) * z.2 i : ℝ) : 𝕋) = _
    rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [← hchar]
  change (u z : 𝕋) = ((u z - L z : ℝ) : 𝕋) + (L z : 𝕋)
  rw [AddCircle.coe_sub, sub_add_cancel]

#print axioms decompose

end CodexAIGC.ContinuousTorusCharacters
