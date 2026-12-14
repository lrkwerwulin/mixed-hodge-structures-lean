import CodexAIGCDeligneTorusRealHopfAlgebra
import CodexAIGCDeligneTorusRealHodgeEquiv

/-! Effective descent of the actual native Hopf coaction to its original
real carrier. Fixedness is derived from the genuine conjugation square;
no real coaction or character decomposition is supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

def carrierDescentData : GeneralComplexRealDescent.Data (RealComplexification.Carrier V) where
  involution := RealComplexification.conj.toLinearMap
  involutive := RealComplexification.conj_conj

def carrierFixedEquiv : V ≃ₗ[ℝ] (carrierDescentData (V := V)).fixedSubspace :=
  (carrierDescentData (V := V)).fixedOfComplexificationEquiv V
    (LinearEquiv.refl ℂ _) (fun _ => rfl)

def coordinateCarrierFixedEquiv : realCoordinates ⊗[ℝ] V ≃ₗ[ℝ]
    (coordinateDescentData.tensor (carrierDescentData (V := V))).fixedSubspace :=
  (TensorProduct.congr fixedCoordinateCarrierEquiv.symm carrierFixedEquiv).trans
    (coordinateDescentData.tensorFixedEquiv (carrierDescentData (V := V)))

def realRepresentationTensorEmbedding : realCoordinates ⊗[ℝ] V →ₗ[ℝ]
    CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
  (coordinateDescentData.tensor (carrierDescentData (V := V))).fixedSubspace.subtype.comp
    coordinateCarrierFixedEquiv.toLinearMap

theorem realRepresentationTensorEmbedding_injective :
    Function.Injective (realRepresentationTensorEmbedding (V := V)) := by
  intro x y h
  apply coordinateCarrierFixedEquiv.injective
  exact Subtype.ext h

@[simp] theorem realRepresentationTensorEmbedding_tmul (a : realCoordinates) (v : V) :
    realRepresentationTensorEmbedding (a ⊗ₜ[ℝ] v) =
      (a : CoordinateAlgebra) ⊗ₜ[ℂ] RealComplexification.realEmbedding V v := by
  change ((coordinateDescentData.tensorFixedEquiv (carrierDescentData (V := V)))
    ((TensorProduct.congr fixedCoordinateCarrierEquiv.symm carrierFixedEquiv)
      (a ⊗ₜ[ℝ] v)) : CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V) = _
  rw [TensorProduct.congr_tmul,GeneralComplexRealDescent.Data.tensorFixedEquiv_tmul]
  rfl

namespace DescendedRepresentation
variable (D : DescendedRepresentation (V := V))

def realCoactionAmbient : V →ₗ[ℝ] CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
  D.val.coaction.restrictScalars ℝ |>.comp (RealComplexification.realEmbedding V)

theorem realCoactionAmbient_fixed (v : V) : realCoactionAmbient D v ∈
    (coordinateDescentData.tensor (carrierDescentData (V := V))).fixedSubspace := by
  change coactionConjugation (D.val.coaction (RealComplexification.realEmbedding V v)) = _
  rw [←D.property,RealComplexification.conj_realEmbedding]
  rfl

def realCoaction : V →ₗ[ℝ] realCoordinates ⊗[ℝ] V :=
  coordinateCarrierFixedEquiv.symm.toLinearMap.comp
    ((realCoactionAmbient D).codRestrict
      (coordinateDescentData.tensor (carrierDescentData (V := V))).fixedSubspace
      (realCoactionAmbient_fixed D))

theorem realCoaction_inclusion (v : V) :
    realRepresentationTensorEmbedding (D.realCoaction v) =
      D.val.coaction (RealComplexification.realEmbedding V v) := by
  change (coordinateCarrierFixedEquiv
    (coordinateCarrierFixedEquiv.symm
      ⟨realCoactionAmbient D v,realCoactionAmbient_fixed D v⟩) :
        CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end DescendedRepresentation
end CodexAIGC.MixedHodge.ComplexDeligneTorus
