import CodexAIGCLocalZeroFormKernel
import Mathlib.Topology.LocallyConstant.Algebra

/-! Closed scalar zero forms on an arbitrary open coordinate domain give
genuine locally constant functions on that domain. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance locallyConstantDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

theorem scalar_zero_form_isLocallyConstant {U : Set E} (hU : IsOpen U)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (hclosed : ∀ x ∈ U, extDerivWithin
      (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f y)) U x = 0) :
    IsLocallyConstant (fun x : U => f x) := by
  have hd := (scalar_zero_form_closed_iff hU.uniqueDiffOn f).mp hclosed
  have hd' : Set.EqOn (fderiv ℝ f) 0 U := by
    intro x hx
    change fderiv ℝ f x = 0
    simpa only [fderivWithin_of_isOpen hU hx] using hd x hx
  intro s
  have ho := hU.isOpen_inter_preimage_of_fderiv_eq_zero
    (hf.differentiableOn (by simp)) hd' s
  have he : (fun x : U => f x) ⁻¹' s =
      Subtype.val ⁻¹' (U ∩ f ⁻¹' s) := by
    ext x
    simp
  rw [he]
  exact ho.preimage continuous_subtype_val

theorem raw_closed_zero_form_isLocallyConstant {U : Set E} (hU : IsOpen U)
    (α : SmoothFormOnRaw E U 0)
    (hclosed : exteriorDerivativeOn hU.uniqueDiffOn 0 (Submodule.Quotient.mk α) = 0) :
    IsLocallyConstant (fun x : U => rawZeroFormScalar α x) := by
  apply scalar_zero_form_isLocallyConstant hU _ (rawZeroFormScalar_contDiffOn α)
  intro x hx
  have hq : (Submodule.Quotient.mk (rawExteriorDerivative hU.uniqueDiffOn 0 α) :
      FormOn E U 1) = 0 := hclosed
  have hd := (class_eq_zero_iff (rawExteriorDerivative hU.uniqueDiffOn 0 α)).mp hq x hx
  change extDerivWithin (α : E → E [⋀^Fin 0]→L[ℝ] ℝ) U x = 0 at hd
  rw [rawZeroForm_eq_from_scalar α] at hd
  exact hd

end CodexAIGC.MixedHodge.LocalDifferentialForms
