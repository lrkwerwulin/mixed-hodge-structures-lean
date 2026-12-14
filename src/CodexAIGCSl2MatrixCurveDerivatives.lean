import Mathlib.Analysis.Matrix.Normed
import CodexAIGCSl2DifferentialMatrixIdentities
import CodexAIGCSl2BookBasis
import CodexAIGCFiniteDimensionalWeakDerivative
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Actual ambient-matrix derivatives of the three SL2 curves at the
identity. These identify their tangent vectors with the frozen book basis. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

abbrev MatrixDerivativeAt (f : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Prop :=
  @HasDerivAt ℝ inferInstance (Matrix (Fin 2) (Fin 2) ℝ)
    (inferInstance : NormedAddCommGroup (Matrix (Fin 2) (Fin 2) ℝ)).toAddCommGroup
    (inferInstance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℝ)).toModule
    inferInstance inferInstance f X t

theorem lowerUnipotent_matrix_hasDerivAt :
    MatrixDerivativeAt (fun t : ℝ => (lowerUnipotent t : Matrix (Fin 2) (Fin 2) ℝ))
      (ell : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [lowerUnipotent, ell, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [lowerUnipotent, ell, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · convert hasDerivAt_id (0 : ℝ) using 1
    all_goals rfl
  · simpa [lowerUnipotent, ell, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

theorem upperUnipotent_matrix_hasDerivAt :
    MatrixDerivativeAt (fun t : ℝ => (upperUnipotent t : Matrix (Fin 2) (Fin 2) ℝ))
      (lambda : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [upperUnipotent, lambda, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · convert hasDerivAt_id (0 : ℝ) using 1
    all_goals rfl
  · simpa [upperUnipotent, lambda, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [upperUnipotent, lambda, LieAlgebra.SpecialLinear.val_single, Matrix.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)

theorem cartanGroupCurve_matrix_hasDerivAt :
    MatrixDerivativeAt (fun t : ℝ => (cartanGroupCurve t : Matrix (Fin 2) (Fin 2) ℝ))
      (b : Matrix (Fin 2) (Fin 2) ℝ) 0 := by
  have hn : CanonicalRealDerivativeAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero, one_mul, mul_one] using
      (Real.hasDerivAt_exp (-0)).comp 0 (hasDerivAt_neg' (0 : ℝ))
  have hp : CanonicalRealDerivativeAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [cartanGroupCurve, diagonalSl2, b, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.single] using hn
  · simpa [cartanGroupCurve, diagonalSl2, b, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [cartanGroupCurve, diagonalSl2, b, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [cartanGroupCurve, diagonalSl2, b, LieAlgebra.SpecialLinear.val_singleSubSingle, Matrix.single, Real.exp_neg] using hp

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
