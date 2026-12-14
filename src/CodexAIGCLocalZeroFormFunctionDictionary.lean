import CodexAIGCLocalClosedZeroForms

/-! The genuine scalar-function dictionary for arbitrary smooth zero
forms on a coordinate domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rawZeroFormScalar {U : Set E} (α : SmoothFormOnRaw E U 0) : E → ℝ :=
  fun x => (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm (α x)

theorem rawZeroFormScalar_contDiffOn {U : Set E} (α : SmoothFormOnRaw E U 0) :
    ContDiffOn ℝ ∞ (rawZeroFormScalar α) U :=
  ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.toContinuousLinearEquiv.contDiff
    (n := ∞)).comp_contDiffOn (rawForm_contDiffOn α)

theorem rawZeroForm_eq_from_scalar {U : Set E} (α : SmoothFormOnRaw E U 0) :
    (α : E → E [⋀^Fin 0]→L[ℝ] ℝ) =
      fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (rawZeroFormScalar α x) := by
  funext x
  exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).apply_symm_apply (α x)).symm

def rawConstantZeroForm {U : Set E} (c : ℝ) : SmoothFormOnRaw E U 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c,
    contDiff_const.contDiffOn⟩

end CodexAIGC.MixedHodge.LocalDifferentialForms
