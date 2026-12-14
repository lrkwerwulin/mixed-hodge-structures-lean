import CodexAIGCLocalFormDomainQuotient

/-! The genuine exterior derivative on actual domain-form classes.
Linearity and independence of representatives are proved on the domain;
the actual linear differential has square zero on open domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local instance derivativeDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)
def rawDerivativeClass {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ) :
    SmoothFormOnRaw E U n →ₗ[ℝ] FormOn E U (n+1) where
  toFun α := Submodule.Quotient.mk (rawExteriorDerivative hU n α)
  map_add' α β := by
    change (Submodule.Quotient.mk (rawExteriorDerivative hU n (α+β)) : FormOn E U (n+1)) =
      Submodule.Quotient.mk (rawExteriorDerivative hU n α + rawExteriorDerivative hU n β)
    apply (class_eq_iff _ _).mpr
    intro x hx
    exact extDerivWithin_add (hU x hx)
      ((rawForm_contDiffOn α).differentiableOn (by simp) x hx)
      ((rawForm_contDiffOn β).differentiableOn (by simp) x hx)
  map_smul' c α := by
    change (Submodule.Quotient.mk (rawExteriorDerivative hU n (c • α)) : FormOn E U (n+1)) =
      Submodule.Quotient.mk (c • rawExteriorDerivative hU n α)
    apply (class_eq_iff _ _).mpr
    intro x hx
    exact extDerivWithin_smul c (α : E → E [⋀^Fin n]→L[ℝ] ℝ) (hU x hx)

theorem rawDerivativeClass_vanishes {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ) :
    vanishingSubmodule E U n ≤ LinearMap.ker (rawDerivativeClass hU n) := by
  intro α hα
  change (Submodule.Quotient.mk (rawExteriorDerivative hU n α) : FormOn E U (n+1)) = 0
  apply (class_eq_zero_iff _).mpr
  intro x hx
  have heq : Set.EqOn (α : E → E [⋀^Fin n]→L[ℝ] ℝ) 0 U := hα
  have h := extDerivWithin_congr' heq hx
  exact h.trans (by
    simp only [extDerivWithin, fderivWithin_zero]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).map_zero)

def exteriorDerivativeOn {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ) :
    FormOn E U n →ₗ[ℝ] FormOn E U (n+1) where
  toFun := Quotient.lift (fun α : SmoothFormOnRaw E U n => rawDerivativeClass hU n α) (by
    intro α β hab
    have heq := (class_eq_iff α β).mp (Quotient.sound hab)
    apply (class_eq_iff _ _).mpr
    intro x hx
    exact extDerivWithin_congr' heq hx)
  map_add' a b := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    refine Submodule.Quotient.induction_on _ b ?_
    intro β
    exact (rawDerivativeClass hU n).map_add α β
  map_smul' c a := by
    refine Submodule.Quotient.induction_on _ a ?_
    intro α
    exact (rawDerivativeClass hU n).map_smul c α
@[simp] theorem exteriorDerivativeOn_mk {U : Set E} (hU : UniqueDiffOn ℝ U) (n : ℕ)
    (α : SmoothFormOnRaw E U n) :
    exteriorDerivativeOn hU n (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (rawExteriorDerivative hU n α) := rfl

theorem exteriorDerivativeOn_comp {U : Set E} (hU : IsOpen U) (n : ℕ) :
    (exteriorDerivativeOn hU.uniqueDiffOn (n+1)).comp
      (exteriorDerivativeOn hU.uniqueDiffOn n) = 0 := by
  apply LinearMap.ext
  intro q
  refine Submodule.Quotient.induction_on _ q ?_
  intro α
  change (Submodule.Quotient.mk (rawExteriorDerivative hU.uniqueDiffOn (n+1)
    (rawExteriorDerivative hU.uniqueDiffOn n α)) : FormOn E U (n+1+1)) = 0
  apply (class_eq_zero_iff _).mpr
  exact rawExteriorDerivative_squared_eqOn hU n α

end CodexAIGC.MixedHodge.LocalDifferentialForms





