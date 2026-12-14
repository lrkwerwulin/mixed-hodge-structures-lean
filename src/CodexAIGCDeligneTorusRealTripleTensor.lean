import CodexAIGCDeligneTorusRealTensorEmbedding

/-! Canonical embeddings of both parenthesizations of the real coordinate
triple tensor product into their native complex tensor products. -/
noncomputable section
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus

def coordinateLeftTripleFixedEquiv :
    (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] realCoordinates ≃ₗ[ℝ]
      ((coordinateDescentData.tensor coordinateDescentData).tensor
        coordinateDescentData).fixedSubspace :=
  (TensorProduct.congr coordinateTensorFixedEquiv.symm
    fixedCoordinateCarrierEquiv.symm).trans
      ((coordinateDescentData.tensor coordinateDescentData).tensorFixedEquiv
        coordinateDescentData)

def coordinateRightTripleFixedEquiv :
    realCoordinates ⊗[ℝ] (realCoordinates ⊗[ℝ] realCoordinates) ≃ₗ[ℝ]
      (coordinateDescentData.tensor
        (coordinateDescentData.tensor coordinateDescentData)).fixedSubspace :=
  (TensorProduct.congr fixedCoordinateCarrierEquiv.symm
    coordinateTensorFixedEquiv.symm).trans
      (coordinateDescentData.tensorFixedEquiv
        (coordinateDescentData.tensor coordinateDescentData))

def realCoordinateLeftTripleEmbedding :
    (realCoordinates ⊗[ℝ] realCoordinates) ⊗[ℝ] realCoordinates →ₗ[ℝ]
      (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) ⊗[ℂ] CoordinateAlgebra :=
  ((coordinateDescentData.tensor coordinateDescentData).tensor
    coordinateDescentData).fixedSubspace.subtype.comp
      coordinateLeftTripleFixedEquiv.toLinearMap

def realCoordinateRightTripleEmbedding :
    realCoordinates ⊗[ℝ] (realCoordinates ⊗[ℝ] realCoordinates) →ₗ[ℝ]
      CoordinateAlgebra ⊗[ℂ] (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) :=
  (coordinateDescentData.tensor
    (coordinateDescentData.tensor coordinateDescentData)).fixedSubspace.subtype.comp
      coordinateRightTripleFixedEquiv.toLinearMap

theorem realCoordinateLeftTripleEmbedding_injective :
    Function.Injective realCoordinateLeftTripleEmbedding := by
  intro x y h
  apply coordinateLeftTripleFixedEquiv.injective
  exact Subtype.ext h

theorem realCoordinateRightTripleEmbedding_injective :
    Function.Injective realCoordinateRightTripleEmbedding := by
  intro x y h
  apply coordinateRightTripleFixedEquiv.injective
  exact Subtype.ext h

@[simp] theorem realCoordinateLeftTripleEmbedding_tmul
    (t : realCoordinates ⊗[ℝ] realCoordinates) (a : realCoordinates) :
    realCoordinateLeftTripleEmbedding (t ⊗ₜ[ℝ] a) =
      realCoordinateTensorEmbedding t ⊗ₜ[ℂ] (a : CoordinateAlgebra) := by
  change (((coordinateDescentData.tensor coordinateDescentData).tensorFixedEquiv
    coordinateDescentData)
      ((TensorProduct.congr coordinateTensorFixedEquiv.symm
        fixedCoordinateCarrierEquiv.symm) (t ⊗ₜ[ℝ] a)) :
        (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra) ⊗[ℂ] CoordinateAlgebra) = _
  rw [TensorProduct.congr_tmul,GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

@[simp] theorem realCoordinateRightTripleEmbedding_tmul
    (a : realCoordinates) (t : realCoordinates ⊗[ℝ] realCoordinates) :
    realCoordinateRightTripleEmbedding (a ⊗ₜ[ℝ] t) =
      (a : CoordinateAlgebra) ⊗ₜ[ℂ] realCoordinateTensorEmbedding t := by
  change ((coordinateDescentData.tensorFixedEquiv
    (coordinateDescentData.tensor coordinateDescentData))
      ((TensorProduct.congr fixedCoordinateCarrierEquiv.symm
        coordinateTensorFixedEquiv.symm) (a ⊗ₜ[ℝ] t)) :
        CoordinateAlgebra ⊗[ℂ] (CoordinateAlgebra ⊗[ℂ] CoordinateAlgebra)) = _
  rw [TensorProduct.congr_tmul,GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

end CodexAIGC.MixedHodge.ComplexDeligneTorus
