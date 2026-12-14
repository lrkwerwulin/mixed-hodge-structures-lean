import Mathlib.Analysis.Matrix.Normed
import CodexAIGCFiniteDimensionalWeakSmoothness
import CodexAIGCFiniteLinearOperatorSmoothness
import CodexAIGCSl2HomogeneousGroupDifferentials
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! An actual globally smooth ambient-matrix extension of polynomial
substitution, before restricting it to the determinant-one matrices. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Matrix.Norms.Elementwise
open scoped ContDiff
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
open MvPolynomial
attribute [local instance] homogeneousNormedAddCommGroup homogeneousNormedSpace

def matrixEntryLinearMap (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixEntry_contDiff (i j : Fin 2) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) := by
  convert (LinearMap.toContinuousLinearMap (matrixEntryLinearMap i j)).contDiff (n := ∞) using 1
  rfl

theorem matrixSubstitution_contDiff_eval (p : Polynomial) (z : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      MvPolynomial.aeval z (matrixSubstitution A p)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [matrixSubstitution] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Matrix (Fin 2) (Fin 2) ℝ => r))
  | add p q hp hq =>
      convert hp.add hq using 1
      ext A
      simp only [map_add]
  | mul_X p i hp =>
      have hi : ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
          MvPolynomial.aeval z (matrixSubstitution A (X i))) := by
        simp only [matrixSubstitution_X, map_sum, map_smul, aeval_X, smul_eq_mul]
        apply ContDiff.sum
        intro j _
        exact (matrixEntry_contDiff i j).mul contDiff_const
      convert hp.mul hi using 1
      all_goals first | rfl | (ext A; simp only [map_mul])

def homogeneousMatrixOperator (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Module.End ℝ (Homogeneous m) where
  toFun p := ⟨matrixSubstitution A (p : Polynomial), matrixSubstitution_homogeneous A p.property⟩
  map_add' p q := by apply Subtype.ext; exact map_add (matrixSubstitution A) _ _
  map_smul' r p := by apply Subtype.ext; exact map_smul (matrixSubstitution A) r _

theorem homogeneousMatrixOperator_contDiff (m : ℕ) (p : Homogeneous m) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousMatrixOperator m A p) := by
  apply contDiff_of_separating_functionals (homogeneousEvaluation m)
    (homogeneousEvaluation_separating m)
  intro z
  exact matrixSubstitution_contDiff_eval (p : Polynomial) z

theorem homogeneousMatrixOperator_group (m : ℕ) (g : RealSl2Group) :
    homogeneousMatrixOperator m (inverseSwapMatrix g) = homogeneousGroupRepresentation m g := rfl

/-- The swapped adjugate is polynomial on all matrices and equals the
swapped inverse on determinant-one matrices. -/
def inverseSwapAdjugateMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := !![A 0 0, -A 1 0; -A 0 1, A 1 1]

theorem inverseSwapAdjugateMatrix_contDiff :
    ContDiff ℝ ∞ inverseSwapAdjugateMatrix := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [inverseSwapAdjugateMatrix] using matrixEntry_contDiff (0 : Fin 2) (0 : Fin 2)
  · simpa [inverseSwapAdjugateMatrix] using (matrixEntry_contDiff (1 : Fin 2) (0 : Fin 2)).neg
  · simpa [inverseSwapAdjugateMatrix] using (matrixEntry_contDiff (0 : Fin 2) (1 : Fin 2)).neg
  · simpa [inverseSwapAdjugateMatrix] using matrixEntry_contDiff (1 : Fin 2) (1 : Fin 2)

theorem inverseSwapAdjugateMatrix_group (g : RealSl2Group) :
    inverseSwapAdjugateMatrix (g : Matrix (Fin 2) (Fin 2) ℝ) = inverseSwapMatrix g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [inverseSwapAdjugateMatrix, inverseSwapMatrix, Matrix.coe_reindexAlgEquiv,
      Matrix.reindex_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

def homogeneousGroupAmbientExtension (m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Module.End ℝ (Homogeneous m) := homogeneousMatrixOperator m (inverseSwapAdjugateMatrix A)

theorem homogeneousGroupAmbientExtension_contDiff (m : ℕ) (p : Homogeneous m) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ => homogeneousGroupAmbientExtension m A p) :=
  (homogeneousMatrixOperator_contDiff m p).comp inverseSwapAdjugateMatrix_contDiff

theorem homogeneousGroupAmbientExtension_restrict (m : ℕ) (g : RealSl2Group) :
    homogeneousGroupAmbientExtension m (g : Matrix (Fin 2) (Fin 2) ℝ) =
      homogeneousGroupRepresentation m g := by
  rw [homogeneousGroupAmbientExtension, inverseSwapAdjugateMatrix_group,
    homogeneousMatrixOperator_group]

theorem homogeneousGroupAmbientExtension_operator_contDiff (m : ℕ) :
    ContDiff ℝ ∞ (fun A : Matrix (Fin 2) (Fin 2) ℝ =>
      Module.End.toContinuousLinearMap (𝕜 := ℝ) (Homogeneous m)
        (homogeneousGroupAmbientExtension m A)) := by
  apply contDiff_operator_of_pointwise
  intro p
  exact homogeneousGroupAmbientExtension_contDiff m p

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
