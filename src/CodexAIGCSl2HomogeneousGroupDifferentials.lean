import CodexAIGCFiniteDimensionalWeakDerivative
import CodexAIGCSl2PolynomialGroupDifferentials
import Mathlib.Algebra.MvPolynomial.Funext

/-! Genuine vector-valued derivatives on the actual homogeneous polynomial
space, lifted from proved scalar evaluations. The induced norm retains
the original additive group and module of the frozen polynomial model. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

abbrev homogeneousNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (Homogeneous m) :=
  NormedAddCommGroup.induced (Homogeneous m) (Fin (m + 1) → ℝ)
    (monomialBasis m).equivFun (monomialBasis m).equivFun.injective

attribute [local instance] homogeneousNormedAddCommGroup

abbrev homogeneousNormedSpace (m : ℕ) : NormedSpace ℝ (Homogeneous m) :=
  NormedSpace.induced ℝ (Homogeneous m) (Fin (m + 1) → ℝ) (monomialBasis m).equivFun

attribute [local instance] homogeneousNormedSpace

def homogeneousEvaluation (m : ℕ) (z : Fin 2 → ℝ) : Module.Dual ℝ (Homogeneous m) :=
  (MvPolynomial.aeval z).toLinearMap.comp
    (MvPolynomial.homogeneousSubmodule (Fin 2) ℝ m).subtype

theorem homogeneousEvaluation_separating (m : ℕ) (p : Homogeneous m)
    (hp : ∀ z : Fin 2 → ℝ, homogeneousEvaluation m z p = 0) : p = 0 := by
  apply Subtype.ext
  apply MvPolynomial.funext
  intro z
  simpa [homogeneousEvaluation] using hp z

theorem homogeneousGroup_lower_hasDerivAt (m : ℕ) (p : Homogeneous m) :
    HasDerivAt (fun t : ℝ => homogeneousGroupRepresentation m (lowerUnipotent t) p)
      (raisingPolynomial m p) 0 := by
  apply hasDerivAt_of_separating_functionals (homogeneousEvaluation m)
    (homogeneousEvaluation_separating m)
  intro z
  change RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
    (polynomialGroupRepresentation (lowerUnipotent t) (p : Polynomial)))
    (MvPolynomial.aeval z (raisingDerivation (p : Polynomial))) 0
  exact polynomialGroup_lower_hasDerivAt_eval (p : Polynomial) z

theorem homogeneousGroup_upper_hasDerivAt (m : ℕ) (p : Homogeneous m) :
    HasDerivAt (fun t : ℝ => homogeneousGroupRepresentation m (upperUnipotent t) p)
      (loweringPolynomial m p) 0 := by
  apply hasDerivAt_of_separating_functionals (homogeneousEvaluation m)
    (homogeneousEvaluation_separating m)
  intro z
  change RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
    (polynomialGroupRepresentation (upperUnipotent t) (p : Polynomial)))
    (MvPolynomial.aeval z (loweringDerivation (p : Polynomial))) 0
  exact polynomialGroup_upper_hasDerivAt_eval (p : Polynomial) z

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
