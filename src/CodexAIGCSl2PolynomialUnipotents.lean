import CodexAIGCSl2PolynomialGroupAction
import CodexAIGCSl2PolynomialFactorialFormula

/-! Actual unipotent matrices and their genuine polynomial substitutions.
These formulas are the input for checking the derivative of the group action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

def lowerUnipotent (t : ℝ) : RealSl2Group :=
  ⟨!![1,0;t,1], by simp [Matrix.det_fin_two]⟩

def upperUnipotent (t : ℝ) : RealSl2Group :=
  ⟨!![1,t;0,1], by simp [Matrix.det_fin_two]⟩

@[simp] theorem lowerUnipotent_zero : lowerUnipotent 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerUnipotent]

@[simp] theorem upperUnipotent_zero : upperUnipotent 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent]

theorem lowerUnipotent_add (s t : ℝ) :
    lowerUnipotent (s+t) = lowerUnipotent s * lowerUnipotent t := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerUnipotent, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upperUnipotent_add (s t : ℝ) :
    upperUnipotent (s+t) = upperUnipotent s * upperUnipotent t := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upperUnipotent, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem inverseSwapMatrix_lower (t : ℝ) :
    inverseSwapMatrix (lowerUnipotent t) = !![1,-t;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseSwapMatrix, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.SpecialLinearGroup.coe_inv, lowerUnipotent, Matrix.adjugate_fin_two]

theorem inverseSwapMatrix_upper (t : ℝ) :
    inverseSwapMatrix (upperUnipotent t) = !![1,0;-t,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseSwapMatrix, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.SpecialLinearGroup.coe_inv, upperUnipotent, Matrix.adjugate_fin_two]

@[simp] theorem polynomialGroup_lower_X_zero (t : ℝ) :
    polynomialGroupRepresentation (lowerUnipotent t) (X (0 : Fin 2)) =
      X (0 : Fin 2) - t • X (1 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (lowerUnipotent t)) (X 0) = _
  rw [inverseSwapMatrix_lower, matrixSubstitution_X]
  simp [Fin.sum_univ_two, sub_eq_add_neg]

@[simp] theorem polynomialGroup_lower_X_one (t : ℝ) :
    polynomialGroupRepresentation (lowerUnipotent t) (X (1 : Fin 2)) = X (1 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (lowerUnipotent t)) (X 1) = _
  rw [inverseSwapMatrix_lower, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

@[simp] theorem polynomialGroup_upper_X_zero (t : ℝ) :
    polynomialGroupRepresentation (upperUnipotent t) (X (0 : Fin 2)) = X (0 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (upperUnipotent t)) (X 0) = _
  rw [inverseSwapMatrix_upper, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

@[simp] theorem polynomialGroup_upper_X_one (t : ℝ) :
    polynomialGroupRepresentation (upperUnipotent t) (X (1 : Fin 2)) =
      X (1 : Fin 2) - t • X (0 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix (upperUnipotent t)) (X 1) = _
  rw [inverseSwapMatrix_upper, matrixSubstitution_X]
  simp [Fin.sum_univ_two, sub_eq_add_neg, add_comm]

theorem polynomialGroup_lower_monomialBasis (m : ℕ) (j : Fin (m+1)) (t : ℝ) :
    polynomialGroupRepresentation (lowerUnipotent t) (monomialBasis m j : Polynomial) =
      (X (0 : Fin 2) - t • X (1 : Fin 2))^(m-j.val) * X (1 : Fin 2)^j.val := by
  rw [monomialBasis_coe_X_powers, map_mul, map_pow, map_pow]
  rw [polynomialGroup_lower_X_zero, polynomialGroup_lower_X_one]

theorem polynomialGroup_upper_monomialBasis (m : ℕ) (j : Fin (m+1)) (t : ℝ) :
    polynomialGroupRepresentation (upperUnipotent t) (monomialBasis m j : Polynomial) =
      X (0 : Fin 2)^(m-j.val) * (X (1 : Fin 2) - t • X (0 : Fin 2))^j.val := by
  rw [monomialBasis_coe_X_powers, map_mul, map_pow, map_pow]
  rw [polynomialGroup_upper_X_zero, polynomialGroup_upper_X_one]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
