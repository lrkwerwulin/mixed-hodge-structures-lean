import CodexAIGCDeligneTorusRealCounitAntipode
import CodexAIGCDeligneTorusRealCoassociativity

/-! Actual counit contraction squares and the two counit identities on
the invariant real coordinate algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

theorem realCoordinateCounit_left_square (t : realCoordinates ⊗[ℝ] realCoordinates) :
    ((TensorProduct.lid ℝ realCoordinates)
      (realCoordinateCounit.rTensor realCoordinates t) : CoordinateAlgebra) =
    (TensorProduct.lid ℂ CoordinateAlgebra)
      ((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero,Subalgebra.coe_zero]
  | add x y hx hy =>
    simp only [LinearMap.map_add,LinearEquiv.map_add,Subalgebra.coe_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      realCoordinateTensorEmbedding_tmul]
    change (realCoordinateCounit a : ℂ) • (b : CoordinateAlgebra) = _
    rw [realCoordinateCounit_complexification]

theorem realCoordinateCounit_right_square (t : realCoordinates ⊗[ℝ] realCoordinates) :
    ((TensorProduct.rid ℝ realCoordinates)
      (realCoordinateCounit.lTensor realCoordinates t) : CoordinateAlgebra) =
    (TensorProduct.rid ℂ CoordinateAlgebra)
      ((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).lTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero,Subalgebra.coe_zero]
  | add x y hx hy =>
    simp only [LinearMap.map_add,LinearEquiv.map_add,Subalgebra.coe_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,
      realCoordinateTensorEmbedding_tmul]
    change (realCoordinateCounit b : ℂ) • (a : CoordinateAlgebra) = _
    rw [realCoordinateCounit_complexification]

theorem realCoordinateCounit_left (a : realCoordinates) :
    realCoordinateCounit.rTensor realCoordinates (realCoordinateComul a) =
      1 ⊗ₜ[ℝ] a := by
  apply (TensorProduct.lid ℝ realCoordinates).injective
  apply Subtype.ext
  rw [realCoordinateCounit_left_square,realCoordinateTensorEmbedding_comul,
    Coalgebra.rTensor_counit_comul,TensorProduct.lid_tmul,TensorProduct.lid_tmul]
  simp only [one_smul]

theorem realCoordinateCounit_right (a : realCoordinates) :
    realCoordinateCounit.lTensor realCoordinates (realCoordinateComul a) =
      a ⊗ₜ[ℝ] 1 := by
  apply (TensorProduct.rid ℝ realCoordinates).injective
  apply Subtype.ext
  rw [realCoordinateCounit_right_square,realCoordinateTensorEmbedding_comul,
    Coalgebra.lTensor_counit_comul,TensorProduct.rid_tmul,TensorProduct.rid_tmul]
  simp only [one_smul]

end CodexAIGC.MixedHodge.ComplexDeligneTorus
