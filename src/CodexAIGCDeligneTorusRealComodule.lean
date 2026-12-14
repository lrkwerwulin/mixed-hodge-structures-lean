import CodexAIGCDeligneTorusRealRepresentationTripleTensor

/-! Actual real Hopf comodules and the coassociative counital coaction
derived from native complex representations with canonical descent. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable (V : Type u) [AddCommGroup V] [Module ℝ V]

structure RealComodule where
  coaction : V →ₗ[ℝ] realCoordinates ⊗[ℝ] V
  coassoc : (TensorProduct.assoc ℝ realCoordinates realCoordinates V).toLinearMap.comp
      ((realCoordinateComul.rTensor V).comp coaction) =
    (coaction.lTensor realCoordinates).comp coaction
  counit : (TensorProduct.lid ℝ V).toLinearMap.comp
      ((realCoordinateCounit.rTensor V).comp coaction) = LinearMap.id

variable {V}
namespace DescendedRepresentation
variable (D : DescendedRepresentation (V := V))

theorem realCoaction_rTensor_square (t : realCoordinates ⊗[ℝ] V) :
    representationLeftTripleEmbedding (realCoordinateComul.rTensor V t) =
    (Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor
      (RealComplexification.Carrier V) (realRepresentationTensorEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul,representationLeftTripleEmbedding_tmul,
      realRepresentationTensorEmbedding_tmul,realCoordinateTensorEmbedding_comul]

theorem realCoaction_lTensor_square (t : realCoordinates ⊗[ℝ] V) :
    representationRightTripleEmbedding (D.realCoaction.lTensor realCoordinates t) =
    D.val.coaction.lTensor CoordinateAlgebra (realRepresentationTensorEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.lTensor_tmul,representationRightTripleEmbedding_tmul,
      realRepresentationTensorEmbedding_tmul,D.realCoaction_inclusion]

theorem realCoaction_coassoc (v : V) :
    TensorProduct.assoc ℝ realCoordinates realCoordinates V
      (realCoordinateComul.rTensor V (D.realCoaction v)) =
    D.realCoaction.lTensor realCoordinates (D.realCoaction v) := by
  apply representationRightTripleEmbedding_injective
  rw [representationTripleEmbedding_assoc,realCoaction_rTensor_square,
    D.realCoaction_lTensor_square,D.realCoaction_inclusion]
  exact D.val.coassoc_apply (RealComplexification.realEmbedding V v)

theorem realCoaction_counit_square (t : realCoordinates ⊗[ℝ] V) :
    RealComplexification.realEmbedding V
      (TensorProduct.lid ℝ V (realCoordinateCounit.rTensor V t)) =
    TensorProduct.lid ℂ (RealComplexification.Carrier V)
      ((Coalgebra.counit (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V) (realRepresentationTensorEmbedding t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul,TensorProduct.lid_tmul,
      realRepresentationTensorEmbedding_tmul]
    rw [(RealComplexification.realEmbedding V).map_smul]
    change (realCoordinateCounit a : ℂ) • RealComplexification.realEmbedding V v = _
    rw [realCoordinateCounit_complexification]

theorem realCoaction_counit (v : V) :
    TensorProduct.lid ℝ V (realCoordinateCounit.rTensor V (D.realCoaction v)) = v := by
  apply RealComplexification.realEmbedding_injective
  rw [realCoaction_counit_square,D.realCoaction_inclusion]
  exact D.val.counit_apply (RealComplexification.realEmbedding V v)

def toRealComodule : RealComodule V where
  coaction := D.realCoaction
  coassoc := by
    apply LinearMap.ext
    intro v
    exact D.realCoaction_coassoc v
  counit := by
    apply LinearMap.ext
    intro v
    exact D.realCoaction_counit v

end DescendedRepresentation
end CodexAIGC.MixedHodge.ComplexDeligneTorus

