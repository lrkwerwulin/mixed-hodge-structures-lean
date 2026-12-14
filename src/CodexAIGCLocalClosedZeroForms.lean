import CodexAIGCLocalExteriorDerivativeOn
import Mathlib.Analysis.Calculus.MeanValue

/-! The actual exterior derivative of scalar zero forms detects a zero
derivative, hence closed scalar zero forms are constant on convex domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_zero_form_closed_iff {U : Set E} (hU : UniqueDiffOn ℝ U) (f : E → ℝ) :
    (∀ x ∈ U, extDerivWithin
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) U x = 0) ↔
    ∀ x ∈ U, fderivWithin ℝ f U x = 0 := by
  constructor
  · intro h x hx
    have he := h x hx
    rw [extDerivWithin_constOfIsEmpty f (hU x hx)] at he
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a (fun _ => v)) he
  · intro h x hx
    rw [extDerivWithin_constOfIsEmpty f (hU x hx), h x hx]
    ext v
    rfl

theorem scalar_zero_form_closed_constant_on_convex {U : Set E}
    (hU : UniqueDiffOn ℝ U) (hconvex : Convex ℝ U) (f : E → ℝ)
    (hf : ContDiffOn ℝ ∞ f U)
    (hclosed : ∀ x ∈ U, extDerivWithin
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) U x = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : f x = f y :=
  hconvex.is_const_of_fderivWithin_eq_zero (hf.differentiableOn (by simp))
    ((scalar_zero_form_closed_iff hU f).mp hclosed) hx hy

end CodexAIGC.MixedHodge.LocalDifferentialForms
