import CodexAIGCRadialHomotopyFormula
import CodexAIGCLocalExteriorDerivativeOn

/-! Constructed primitives for the genuine domain-form
quotient on open domains star-shaped about zero. Only closedness is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Topology
attribute [local instance 2000] NormedAddCommGroup.toAddCommGroup
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
local instance (priority := 2000) (A : Type*) [NormedAddCommGroup A] : TopologicalSpace A :=
  (inferInstance : NormedAddCommGroup A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance 2000] NormedSpace.toModule
attribute [local instance 2000] PseudoMetricSpace.toUniformSpace
attribute [local instance 2000] UniformSpace.toTopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
open Set ContinuousAlternatingMap RadialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance radialDomainHasQuotient (U : Set E) (n : ℕ) :
    HasQuotient (SmoothFormOnRaw E U n) (Submodule ℝ (SmoothFormOnRaw E U n)) :=
  Submodule.hasQuotient (R := ℝ) (M := SmoothFormOnRaw E U n)

/-- The representative is an actual integral, with smoothness derived. -/
def rawRadialPrimitive {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (n : ℕ) (α : SmoothFormOnRaw E U (n + 1)) : SmoothFormOnRaw E U n :=
  ⟨radialHomotopy (α : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ),
    radialHomotopy_contDiffOn hU hstar _ (rawForm_contDiffOn α)⟩

omit [FiniteDimensional ℝ E] in
lemma rawExteriorDerivative_eq_extDeriv {U : Set E} (hU : IsOpen U)
    (n : ℕ) (α : SmoothFormOnRaw E U n) {x : E} (hx : x ∈ U) :
    rawExteriorDerivative hU.uniqueDiffOn n α x = extDeriv
      (α : E → E [⋀^Fin n]→L[ℝ] ℝ) x := by
  change alternatizeUncurryFin (fderivWithin ℝ _ U x) =
    alternatizeUncurryFin (fderiv ℝ _ x)
  rw [fderivWithin_of_isOpen hU hx]

/-- Actual positive-degree closed sections of FormOn are exact. -/
theorem formOn_radial_poincare {U : Set E} (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) (n : ℕ) (α : FormOn E U (n + 1))
    (hclosed : exteriorDerivativeOn hU.uniqueDiffOn (n + 1) α = 0) :
    ∃ β : FormOn E U n, exteriorDerivativeOn hU.uniqueDiffOn n β = α := by
  revert hclosed
  refine Submodule.Quotient.induction_on _ α ?_
  intro a ha
  have hz : ∀ x ∈ U, rawExteriorDerivative hU.uniqueDiffOn (n + 1) a x = 0 :=
    (class_eq_zero_iff _).mp ha
  have hd : ∀ x ∈ U, extDeriv (a : E → E [⋀^Fin (n + 1)]→L[ℝ] ℝ) x = 0 := by
    intro x hx
    exact (rawExteriorDerivative_eq_extDeriv hU (n + 1) a hx).symm.trans (hz x hx)
  refine ⟨Submodule.Quotient.mk (rawRadialPrimitive hU hstar n a), ?_⟩
  apply (class_eq_iff _ _).mpr
  intro x hx
  rw [rawExteriorDerivative_eq_extDeriv hU n _ hx]
  exact radialHomotopy_closed hU hstar _ (rawForm_contDiffOn a) hd hx

end CodexAIGC.MixedHodge.LocalDifferentialForms



