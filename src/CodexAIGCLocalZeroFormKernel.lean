import CodexAIGCLocalZeroFormFunctionDictionary

/-! Actual closed zero-form classes on a nonempty convex domain are
constant classes, derived from the genuine exterior differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance zeroKernelDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

theorem closed_zero_form_class_eq_constant {U : Set E}
    (hU : UniqueDiffOn ℝ U) (hconvex : Convex ℝ U)
    (α : SmoothFormOnRaw E U 0) {x : E} (hx : x ∈ U)
    (hclosed : exteriorDerivativeOn hU 0 (Submodule.Quotient.mk α) = 0) :
    (Submodule.Quotient.mk α : FormOn E U 0) =
      Submodule.Quotient.mk (rawConstantZeroForm (rawZeroFormScalar α x)) := by
  have hraw : ∀ y ∈ U, extDerivWithin
      (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0)
        (rawZeroFormScalar α z)) U y = 0 := by
    intro y hy
    have hq : (Submodule.Quotient.mk (rawExteriorDerivative hU 0 α) : FormOn E U 1) = 0 :=
      hclosed
    have hd := (class_eq_zero_iff (rawExteriorDerivative hU 0 α)).mp hq y hy
    change extDerivWithin (α : E → E [⋀^Fin 0]→L[ℝ] ℝ) U y = 0 at hd
    rw [rawZeroForm_eq_from_scalar α] at hd
    exact hd
  apply (class_eq_iff _ _).mpr
  intro y hy
  have hs := scalar_zero_form_closed_constant_on_convex hU hconvex
    (rawZeroFormScalar α) (rawZeroFormScalar_contDiffOn α) hraw hy hx
  change α y = ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (rawZeroFormScalar α x)
  rw [congrFun (rawZeroForm_eq_from_scalar α) y, hs]

theorem constant_zero_form_class_closed {U : Set E}
    (hU : UniqueDiffOn ℝ U) (c : ℝ) :
    exteriorDerivativeOn hU 0 (Submodule.Quotient.mk (rawConstantZeroForm (U := U) c)) = 0 := by
  change (Submodule.Quotient.mk (rawExteriorDerivative hU 0
    (rawConstantZeroForm c)) : FormOn E U 1) = 0
  apply (class_eq_zero_iff _).mpr
  intro x hx
  change extDerivWithin
    (fun _ : E => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) c) U x = 0
  rw [extDerivWithin_constOfIsEmpty (fun _ : E => c) (hU x hx), fderivWithin_fun_const]
  ext v
  rfl

end CodexAIGC.MixedHodge.LocalDifferentialForms
