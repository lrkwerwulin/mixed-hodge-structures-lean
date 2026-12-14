import CodexAIGCSl2DifferentialMatrixIdentities
import CodexAIGCSl2PolynomialFactorialFormula

/-! The actual matrix printed before Corollary 1.26. Its sign is
distinguished from the opposite Weyl matrix used in the conjugation proof. -/
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial

def sourceWeilGroupElement : RealSl2Group :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

theorem sourceWeilGroupElement_eq_weyl_inverse :
    sourceWeilGroupElement = weylGroupElement⁻¹ := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [sourceWeilGroupElement, weylGroupElement,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

theorem inverseSwapMatrix_sourceWeil :
    inverseSwapMatrix sourceWeilGroupElement = !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseSwapMatrix, sourceWeilGroupElement, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

@[simp] theorem polynomialGroup_sourceWeil_X_zero :
    polynomialGroupRepresentation sourceWeilGroupElement (X (0 : Fin 2)) = X (1 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix sourceWeilGroupElement) (X 0) = _
  rw [inverseSwapMatrix_sourceWeil, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

@[simp] theorem polynomialGroup_sourceWeil_X_one :
    polynomialGroupRepresentation sourceWeilGroupElement (X (1 : Fin 2)) = -X (0 : Fin 2) := by
  change matrixSubstitution (inverseSwapMatrix sourceWeilGroupElement) (X 1) = _
  rw [inverseSwapMatrix_sourceWeil, matrixSubstitution_X]
  simp [Fin.sum_univ_two]

theorem polynomialGroup_sourceWeil_monomial (m : ℕ) (j : Fin (m + 1)) :
    polynomialGroupRepresentation sourceWeilGroupElement (monomialBasis m j : Polynomial) =
      ((-1 : ℝ) ^ j.val) •
        (X (0 : Fin 2) ^ j.val * X (1 : Fin 2) ^ (m - j.val)) := by
  rw [monomialBasis_coe_X_powers, map_mul, map_pow, map_pow,
    polynomialGroup_sourceWeil_X_zero, polynomialGroup_sourceWeil_X_one]
  rw [← neg_one_smul ℝ (X (0 : Fin 2)), smul_pow, mul_smul_comm, mul_comm]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
