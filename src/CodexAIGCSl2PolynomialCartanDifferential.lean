import CodexAIGCSl2MultiplicityGroupDifferentials
import CodexAIGCSl2DifferentialMatrixIdentities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The actual diagonal Cartan curve has derivative equal to the book's
grading operator, first on polynomial evaluations and then on the actual
homogeneous and primitive tensor-multiplicity representation spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
namespace CodexAIGC.MixedHodge.Sl2Lefschetz
namespace PolynomialModel
open MvPolynomial

theorem inverseSwapMatrix_cartan (t : ℝ) :
    inverseSwapMatrix (cartanGroupCurve t) = !![Real.exp (-t), 0; 0, Real.exp t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseSwapMatrix, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.SpecialLinearGroup.coe_inv, cartanGroupCurve, diagonalSl2,
      Matrix.adjugate_fin_two, Real.exp_neg]

@[simp] theorem polynomialGroup_cartan_X_zero (t : ℝ) :
    polynomialGroupRepresentation (cartanGroupCurve t) (X (0 : Fin 2)) =
      Real.exp (-t) • X (0 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (cartanGroupCurve t)) (X 0) = _
  rw [inverseSwapMatrix_cartan, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

@[simp] theorem polynomialGroup_cartan_X_one (t : ℝ) :
    polynomialGroupRepresentation (cartanGroupCurve t) (X (1 : Fin 2)) =
      Real.exp t • X (1 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (cartanGroupCurve t)) (X 1) = _
  rw [inverseSwapMatrix_cartan, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

theorem polynomialGroup_cartan_hasDerivAt_eval (p : Polynomial) (z : Fin 2 → ℝ) :
    RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
      (polynomialGroupRepresentation (cartanGroupCurve t) p))
      (MvPolynomial.aeval z (gradingDerivation p)) 0 := by
  apply polynomialGroup_curve_hasDerivAt_eval cartanGroupCurve cartanGroupCurve_zero
    gradingDerivation z
  intro i
  fin_cases i
  · convert ((hasDerivAt_id (0 : ℝ)).neg.exp).mul_const (z 0) using 1
    · ext t
      change MvPolynomial.aeval z
        (polynomialGroupRepresentation (cartanGroupCurve t) (X (0 : Fin 2))) =
        Real.exp (-t) * z 0
      simp [smul_eq_mul]
    · simp [gradingDerivation, MvPolynomial.pderiv_X, smul_eq_mul]
  · convert (Real.hasDerivAt_exp (0 : ℝ)).mul_const (z 1) using 1
    · ext t
      change MvPolynomial.aeval z
        (polynomialGroupRepresentation (cartanGroupCurve t) (X (1 : Fin 2))) =
        Real.exp t * z 1
      simp [smul_eq_mul]
    · simp [gradingDerivation, MvPolynomial.pderiv_X, smul_eq_mul]

attribute [local instance] homogeneousNormedAddCommGroup homogeneousNormedSpace

theorem homogeneousGroup_cartan_hasDerivAt (m : ℕ) (p : Homogeneous m) :
    HasDerivAt (fun t : ℝ => homogeneousGroupRepresentation m (cartanGroupCurve t) p)
      (gradingPolynomial m p) 0 := by
  apply hasDerivAt_of_separating_functionals (homogeneousEvaluation m)
    (homogeneousEvaluation_separating m)
  intro z
  change RealDerivativeAt (fun t : ℝ => MvPolynomial.aeval z
    (polynomialGroupRepresentation (cartanGroupCurve t) (p : Polynomial)))
    (MvPolynomial.aeval z (gradingDerivation (p : Polynomial))) 0
  exact polynomialGroup_cartan_hasDerivAt_eval (p : Polynomial) z

end PolynomialModel

open scoped TensorProduct DirectSum
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [LieRingModule RealSl2 V] [LieModule ℝ RealSl2 V] [FiniteDimensional ℝ V]

attribute [local instance] PolynomialModel.homogeneousNormedAddCommGroup
  PolynomialModel.homogeneousNormedSpace

local instance (m : ℕ) : AddCommGroup (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (AddCommGroup (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))
local instance (m : ℕ) : Module ℝ (polynomialMultiplicity (V := V) m) :=
  inferInstanceAs (Module ℝ (PolynomialModel.Homogeneous m ⊗[ℝ]
    TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)))

theorem bookPolynomialGroup_cartan_hasDerivAt_generator (m : ℕ)
    (p : PolynomialModel.Homogeneous m)
    (v : TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m)) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.cartanGroupCurve t) (polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)))
      (⁅b, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆) 0 := by
  let f : PolynomialModel.Homogeneous m →ₗ[ℝ] V :=
    (polynomialMultiplicityMap (V := V) m).comp
      ((TensorProduct.mk ℝ (PolynomialModel.Homogeneous m)
        (TrivialMultiplicity (bookPrimitiveWeightSpace (V := V) m))).flip v)
  let fc : PolynomialModel.Homogeneous m →L[ℝ] V := f.toContinuousLinearMap
  have h := fc.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (PolynomialModel.homogeneousGroup_cartan_hasDerivAt m p)
  convert h using 1
  · ext t
    exact bookPolynomialGroupRepresentation_multiplicity (V := V)
      (PolynomialModel.cartanGroupCurve t) m p v
  · change ⁅b, polynomialMultiplicityMap (V := V) m (p ⊗ₜ[ℝ] v)⁆ =
      polynomialMultiplicityMap (V := V) m (PolynomialModel.gradingPolynomial m p ⊗ₜ[ℝ] v)
    rw [← PolynomialModel.homogeneous_b]
    exact (polynomialMultiplicityMap_lie_tmul m b p v).symm

theorem bookPolynomialGroup_cartan_hasDerivAt (x : V) :
    HasDerivAt (fun t : ℝ => bookPolynomialGroupRepresentation (V := V)
      (PolynomialModel.cartanGroupCurve t) x) (⁅b, x⁆) 0 := by
  apply linearCurve_hasDerivAt_of_span
    (fun t => bookPolynomialGroupRepresentation (V := V) (PolynomialModel.cartanGroupCurve t))
    (LieModule.toEnd ℝ RealSl2 V b) (polynomialMultiplicityGenerators (V := V))
    polynomialMultiplicityGenerators_span
  rintro _ ⟨m, p, v, rfl⟩
  exact bookPolynomialGroup_cartan_hasDerivAt_generator m p v

end CodexAIGC.MixedHodge.Sl2Lefschetz
