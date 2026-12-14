import CodexAIGCDeligneTorusRealTripleTensor

/-! Associator and tensoring squares reflect native coassociativity to
the actual invariant real coordinate coproduct. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

theorem realCoordinateTripleEmbedding_assoc
    (t : (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] realCoordinates) :
    realCoordinateRightTripleEmbedding
      (TensorProduct.assoc ℝ realCoordinates realCoordinates realCoordinates t) =
    TensorProduct.assoc ℂ CoordinateAlgebra CoordinateAlgebra CoordinateAlgebra
      (realCoordinateLeftTripleEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero, LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul t c =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,LinearMap.map_zero, LinearEquiv.map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul,LinearMap.map_add,LinearEquiv.map_add,hx,hy]
    | tmul a b =>
      simp only [TensorProduct.assoc_tmul,realCoordinateLeftTripleEmbedding_tmul,
        realCoordinateRightTripleEmbedding_tmul,realCoordinateTensorEmbedding_tmul]

theorem realCoordinateTripleEmbedding_rTensor_comul
    (t : realCoordinates ⊗[ℝ] realCoordinates) :
    realCoordinateLeftTripleEmbedding (realCoordinateComul.rTensor realCoordinates t) =
      (Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.rTensor_tmul,realCoordinateLeftTripleEmbedding_tmul,
      realCoordinateTensorEmbedding_tmul,realCoordinateTensorEmbedding_comul]

theorem realCoordinateTripleEmbedding_lTensor_comul
    (t : realCoordinates ⊗[ℝ] realCoordinates) :
    realCoordinateRightTripleEmbedding (realCoordinateComul.lTensor realCoordinates t) =
      (Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).lTensor CoordinateAlgebra
        (realCoordinateTensorEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a b =>
    simp only [LinearMap.lTensor_tmul,realCoordinateRightTripleEmbedding_tmul,
      realCoordinateTensorEmbedding_tmul,realCoordinateTensorEmbedding_comul]

theorem realCoordinateComul_coassoc (a : realCoordinates) :
    TensorProduct.assoc ℝ realCoordinates realCoordinates realCoordinates
      (realCoordinateComul.rTensor realCoordinates (realCoordinateComul a)) =
    realCoordinateComul.lTensor realCoordinates (realCoordinateComul a) := by
  apply realCoordinateRightTripleEmbedding_injective
  rw [realCoordinateTripleEmbedding_assoc,
    realCoordinateTripleEmbedding_rTensor_comul,
    realCoordinateTripleEmbedding_lTensor_comul,realCoordinateTensorEmbedding_comul]
  exact Coalgebra.coassoc_apply (a : CoordinateAlgebra)

end CodexAIGC.MixedHodge.ComplexDeligneTorus


