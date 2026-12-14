import CodexAIGCDeligneTorusRealRepresentationScalarSquare

/-! Canonical triple tensor embeddings for the real coordinate algebra
and an arbitrary original real representation carrier. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def representationLeftTripleFixedEquiv :
    (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] V ≃ₗ[ℝ]
      ((coordinateDescentData.tensor coordinateDescentData).tensor
        (carrierDescentData (V := V))).fixedSubspace :=
  (TensorProduct.congr coordinateTensorFixedEquiv.symm carrierFixedEquiv).trans
    ((coordinateDescentData.tensor coordinateDescentData).tensorFixedEquiv
      (carrierDescentData (V := V)))

def representationRightTripleFixedEquiv :
    realCoordinates ⊗[ℝ] (realCoordinates ⊗[ℝ] V) ≃ₗ[ℝ]
      (coordinateDescentData.tensor
        (coordinateDescentData.tensor (carrierDescentData (V := V)))).fixedSubspace :=
  (TensorProduct.congr fixedCoordinateCarrierEquiv.symm coordinateCarrierFixedEquiv).trans
    (coordinateDescentData.tensorFixedEquiv
      (coordinateDescentData.tensor (carrierDescentData (V := V))))

def representationLeftTripleEmbedding :
    (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] V →ₗ[ℝ]
      (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) ⊗[ℂ] RealComplexification.Carrier V :=
  ((coordinateDescentData.tensor coordinateDescentData).tensor
    (carrierDescentData (V := V))).fixedSubspace.subtype.comp
      representationLeftTripleFixedEquiv.toLinearMap

def representationRightTripleEmbedding :
    realCoordinates ⊗[ℝ] (realCoordinates ⊗[ℝ] V) →ₗ[ℝ]
      CoordinateAlgebra ⊗[ℂ] (CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V) :=
  (coordinateDescentData.tensor
    (coordinateDescentData.tensor (carrierDescentData (V := V)))).fixedSubspace.subtype.comp
      representationRightTripleFixedEquiv.toLinearMap

theorem representationRightTripleEmbedding_injective :
    Function.Injective (representationRightTripleEmbedding (V := V)) := by
  intro x y h
  apply representationRightTripleFixedEquiv.injective
  exact Subtype.ext h

@[simp] theorem representationLeftTripleEmbedding_tmul
    (t : realCoordinates ⊗[ℝ] realCoordinates) (v : V) :
    representationLeftTripleEmbedding (t ⊗ₜ[ℝ] v) =
      realCoordinateTensorEmbedding t ⊗ₜ[ℂ] RealComplexification.realEmbedding V v := by
  change (((coordinateDescentData.tensor coordinateDescentData).tensorFixedEquiv
    (carrierDescentData (V := V)))
    ((TensorProduct.congr coordinateTensorFixedEquiv.symm carrierFixedEquiv)
      (t ⊗ₜ[ℝ] v)) :
        (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) ⊗[ℂ] RealComplexification.Carrier V) = _
  rw [TensorProduct.congr_tmul,GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

@[simp] theorem representationRightTripleEmbedding_tmul
    (a : realCoordinates) (t : realCoordinates ⊗[ℝ] V) :
    representationRightTripleEmbedding (a ⊗ₜ[ℝ] t) =
      (a : CoordinateAlgebra) ⊗ₜ[ℂ] realRepresentationTensorEmbedding t := by
  change ((coordinateDescentData.tensorFixedEquiv
    (coordinateDescentData.tensor (carrierDescentData (V := V))))
    ((TensorProduct.congr fixedCoordinateCarrierEquiv.symm coordinateCarrierFixedEquiv)
      (a ⊗ₜ[ℝ] t)) :
        CoordinateAlgebra ⊗[ℂ] (CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V)) = _
  rw [TensorProduct.congr_tmul,GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

theorem representationTripleEmbedding_assoc
    (t : (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] V) :
    representationRightTripleEmbedding (TensorProduct.assoc ℝ realCoordinates realCoordinates V t) =
    TensorProduct.assoc ℂ CoordinateAlgebra CoordinateAlgebra (RealComplexification.Carrier V)
      (representationLeftTripleEmbedding t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
  | tmul t v =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul,LinearMap.map_zero,LinearEquiv.map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul,LinearMap.map_add,LinearEquiv.map_add,hx,hy]
    | tmul a b =>
      simp only [TensorProduct.assoc_tmul,representationLeftTripleEmbedding_tmul,
        representationRightTripleEmbedding_tmul,realCoordinateTensorEmbedding_tmul,
        realRepresentationTensorEmbedding_tmul]

end CodexAIGC.MixedHodge.ComplexDeligneTorus
