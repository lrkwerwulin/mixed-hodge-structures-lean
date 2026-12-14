import CodexAIGCTateLatticeHodge
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The genuine native complexification of the embedded Tate lattice is
canonically the complex line, with the actual generator (2πi)^n.
The comparison sends z tensor x to z times the literal embedded x. -/
noncomputable section
namespace CodexAIGC.MixedHodge.TateComplexLattice
open scoped TensorProduct

def periodLinearEquiv (n : ℤ) : ℂ ≃ₗ[ℂ] ℂ where
  toFun z := period n * z
  invFun z := period (-n) * z
  left_inv z := by
    change period (-n) * (period n * z) = z
    rw [← mul_assoc, period_neg_mul, one_mul]
  right_inv z := by
    change period n * (period (-n) * z) = z
    rw [← mul_assoc, period_mul_neg, one_mul]
  map_add' z w := mul_add _ _ _
  map_smul' c z := by
    change period n * (c * z) = c * (period n * z)
    ring

variable (R : Type*) [CommRing R] [Algebra R ℂ]

def complexEvaluationEquiv (n : ℤ) (hR : Function.Injective (algebraMap R ℂ)) :
    (ℂ ⊗[R] Carrier R n) ≃ₗ[ℂ] ℂ :=
  (((coefficientEquiv R n hR).symm.baseChange R ℂ _ _).trans
    (TensorProduct.AlgebraTensorModule.rid R ℂ ℂ)).trans (periodLinearEquiv n)

theorem complexEvaluationEquiv_tmul (n : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) (z : ℂ) (x : Carrier R n) :
    complexEvaluationEquiv R n hR (z ⊗ₜ[R] x) = z * (x : ℂ) := by
  change period n * ((coefficientEquiv R n hR).symm x • z) = z * (x : ℂ)
  rw [Algebra.smul_def, ← coefficientEquiv_symm_period R n hR x]
  ring

variable [Algebra R ℝ] [IsScalarTower R ℝ ℂ]

theorem complexEvaluationEquiv_hodge (n p : ℤ)
    (hR : Function.Injective (algebraMap R ℂ)) :
    ((hodge R n).hodge.step p).map (complexEvaluationEquiv R n hR).toLinearMap =
      (DecreasingFiltration.concentrated (-n) : DecreasingFiltration ℂ ℂ).step p := by
  rw [hodge_step]
  by_cases hp : p ≤ -n
  · simp only [hp, if_true, Submodule.map_top, DecreasingFiltration.concentrated]
    exact LinearMap.range_eq_top.mpr (complexEvaluationEquiv R n hR).surjective
  · simp [hp, DecreasingFiltration.concentrated]

end CodexAIGC.MixedHodge.TateComplexLattice
