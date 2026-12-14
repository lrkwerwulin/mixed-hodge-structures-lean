import CodexAIGCSmoothDifferentialForms

/-! Actual smooth forms on coordinate domains, before global chart gluing.
Values outside the domain are not identified with section values. The
exterior derivative and its square are asserted on the genuine domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open Set
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def smoothOnSubmodule (U : Set E) (n : ℕ) :
    Submodule ℝ (E → E [⋀^Fin n]→L[ℝ] ℝ) where
  carrier := {α | ContDiffOn ℝ ∞ α U}
  zero_mem' := contDiff_const.contDiffOn
  add_mem' := by
    intro α β hα hβ
    change ContDiffOn ℝ ∞ α U at hα
    change ContDiffOn ℝ ∞ β U at hβ
    exact hα.add hβ
  smul_mem' := by
    intro c α hα
    change ContDiffOn ℝ ∞ α U at hα
    change ContDiffOn ℝ ∞ (c • α) U
    exact hα.const_smul c

abbrev SmoothFormOnRaw (U : Set E) (n : ℕ) := ↥(smoothOnSubmodule E U n)

instance rawFormCoeFun {U : Set E} {n : ℕ} :
    CoeFun (SmoothFormOnRaw E U n) (fun _ => E → E [⋀^Fin n]→L[ℝ] ℝ) :=
  ⟨fun α => α.val⟩

variable {E}

theorem rawForm_contDiffOn {U : Set E} {n : ℕ} (α : SmoothFormOnRaw E U n) :
    ContDiffOn ℝ ∞ (α : E → E [⋀^Fin n]→L[ℝ] ℝ) U := α.property

theorem smooth_extDerivWithin {U : Set E} (hU : UniqueDiffOn ℝ U) {n : ℕ}
    (α : SmoothFormOnRaw E U n) :
    ContDiffOn ℝ ∞ (extDerivWithin (α : E → E [⋀^Fin n]→L[ℝ] ℝ) U) U := by
  convert ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff (n := ∞)).comp_contDiffOn
    ((rawForm_contDiffOn α).fderivWithin hU (m := ∞) (by simp)) using 1
  funext x
  exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply _).symm

def rawExteriorDerivative {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ)
    (α : SmoothFormOnRaw E U n) : SmoothFormOnRaw E U (n+1) :=
  ⟨extDerivWithin (α : E → E [⋀^Fin n]→L[ℝ] ℝ) U, smooth_extDerivWithin hU α⟩

theorem real_minSmoothness_two_le_infty : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

theorem rawExteriorDerivative_squared_eqOn {U : Set E} (hU : IsOpen U) (n : ℕ)
    (α : SmoothFormOnRaw E U n) :
    Set.EqOn (rawExteriorDerivative hU.uniqueDiffOn (n+1)
      (rawExteriorDerivative hU.uniqueDiffOn n α) : E → E [⋀^Fin (n+1+1)]→L[ℝ] ℝ) 0 U := by
  intro x hx
  have hxc : x ∈ closure (interior U) := by
    rw [hU.interior_eq]
    exact subset_closure hx
  exact extDerivWithin_extDerivWithin_eqOn (rawForm_contDiffOn α)
    real_minSmoothness_two_le_infty hU.uniqueDiffOn ⟨hx, hxc⟩

theorem rawExteriorDerivative_eqOn {U : Set E} (hU : UniqueDiffOn ℝ U) {n : ℕ}
    (α β : SmoothFormOnRaw E U n)
    (h : Set.EqOn (α : E → E [⋀^Fin n]→L[ℝ] ℝ) β U) :
    Set.EqOn (rawExteriorDerivative hU n α : E → E [⋀^Fin (n+1)]→L[ℝ] ℝ)
      (rawExteriorDerivative hU n β) U :=
  fun _ hx => extDerivWithin_congr' h hx

end CodexAIGC.MixedHodge.LocalDifferentialForms
