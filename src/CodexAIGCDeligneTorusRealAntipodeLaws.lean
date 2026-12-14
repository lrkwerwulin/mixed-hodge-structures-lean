import CodexAIGCDeligneTorusRealCounitLaws

/-! Genuine antipode multiplication squares reflect the native complex
Hopf antipode identities to the invariant real coordinate algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

theorem realCoordinateAntipode_left_square (t : realCoordinates ⊗[ℝ] realCoordinates) :
    (LinearMap.mul' ℝ realCoordinates
      (realCoordinateAntipode.rTensor realCoordinates t) : CoordinateAlgebra) =
    LinearMap.mul' ℂ CoordinateAlgebra
      ((HopfAlgebra.antipode ℂ).rTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,Subalgebra.coe_zero]
  | add x y hx hy => simp only [LinearMap.map_add,Subalgebra.coe_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul,LinearMap.mul'_apply,
      realCoordinateTensorEmbedding_tmul,Subalgebra.coe_mul,realCoordinateAntipode_coe]

theorem realCoordinateAntipode_right_square (t : realCoordinates ⊗[ℝ] realCoordinates) :
    (LinearMap.mul' ℝ realCoordinates
      (realCoordinateAntipode.lTensor realCoordinates t) : CoordinateAlgebra) =
    LinearMap.mul' ℂ CoordinateAlgebra
      ((HopfAlgebra.antipode ℂ).lTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,Subalgebra.coe_zero]
  | add x y hx hy => simp only [LinearMap.map_add,Subalgebra.coe_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul,LinearMap.mul'_apply,
      realCoordinateTensorEmbedding_tmul,Subalgebra.coe_mul,realCoordinateAntipode_coe]

theorem realCoordinateAntipode_left (a : realCoordinates) :
    LinearMap.mul' ℝ realCoordinates
      (realCoordinateAntipode.rTensor realCoordinates (realCoordinateComul a)) =
    algebraMap ℝ realCoordinates (realCoordinateCounit a) := by
  apply Subtype.ext
  rw [realCoordinateAntipode_left_square,realCoordinateTensorEmbedding_comul,
    HopfAlgebra.mul_antipode_rTensor_comul_apply]
  change algebraMap ℂ CoordinateAlgebra (Coalgebra.counit (a : CoordinateAlgebra)) =
    algebraMap ℝ CoordinateAlgebra (realCoordinateCounit a)
  rw [←realCoordinateCounit_complexification]
  exact (IsScalarTower.algebraMap_apply ℝ ℂ CoordinateAlgebra _).symm

theorem realCoordinateAntipode_right (a : realCoordinates) :
    LinearMap.mul' ℝ realCoordinates
      (realCoordinateAntipode.lTensor realCoordinates (realCoordinateComul a)) =
    algebraMap ℝ realCoordinates (realCoordinateCounit a) := by
  apply Subtype.ext
  rw [realCoordinateAntipode_right_square,realCoordinateTensorEmbedding_comul,
    HopfAlgebra.mul_antipode_lTensor_comul_apply]
  change algebraMap ℂ CoordinateAlgebra (Coalgebra.counit (a : CoordinateAlgebra)) =
    algebraMap ℝ CoordinateAlgebra (realCoordinateCounit a)
  rw [←realCoordinateCounit_complexification]
  exact (IsScalarTower.algebraMap_apply ℝ ℂ CoordinateAlgebra _).symm

end CodexAIGC.MixedHodge.ComplexDeligneTorus
