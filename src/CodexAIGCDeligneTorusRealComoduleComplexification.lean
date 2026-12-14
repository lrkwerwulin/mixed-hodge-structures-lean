import CodexAIGCDeligneTorusRealComodule

/-! Scalar extension of an actual real Hopf comodule. Canonical
conjugation compatibility is derived for its complexified coaction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
universe u
namespace CodexAIGC.MixedHodge.ComplexDeligneTorus
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem realRepresentationTensorComplexificationEquiv_conjugation
    (x : RealComplexification.Carrier (realCoordinates ⊗[ℝ] V)) :
    realRepresentationTensorComplexificationEquiv (RealComplexification.conj x) =
      coactionConjugation (realRepresentationTensorComplexificationEquiv x) := by
  change (coordinateDescentData.tensor (carrierDescentData (V := V))).complexificationEquiv
    ((coordinateCarrierFixedEquiv.toLinearMap.baseChange ℂ) (RealComplexification.conj x)) = _
  rw [RealComplexification.baseChange_conj coordinateCarrierFixedEquiv.toLinearMap x,
    GeneralComplexRealDescent.Data.complexificationEquiv_conjugation]
  rfl

namespace RealComodule
variable (C : RealComodule V)

def nativeCoaction : RealComplexification.Carrier V →ₗ[ℂ]
    CoordinateAlgebra ⊗[ℂ] RealComplexification.Carrier V :=
  realRepresentationTensorComplexificationEquiv.toLinearMap.comp (C.coaction.baseChange ℂ)

theorem nativeCoaction_realEmbedding (v : V) :
    C.nativeCoaction (RealComplexification.realEmbedding V v) =
      realRepresentationTensorEmbedding (C.coaction v) := by
  change realRepresentationTensorComplexificationEquiv
    ((C.coaction.baseChange ℂ) (1 ⊗ₜ[ℝ] v)) = _
  rw [LinearMap.baseChange_tmul,realRepresentationTensorComplexificationEquiv_tmul,one_smul]

theorem nativeCoaction_conjugation (x : RealComplexification.Carrier V) :
    C.nativeCoaction (RealComplexification.conj x) = coactionConjugation (C.nativeCoaction x) := by
  change realRepresentationTensorComplexificationEquiv
    ((C.coaction.baseChange ℂ) (RealComplexification.conj x)) = _
  have hx : (C.coaction.baseChange ℂ) (RealComplexification.conj x) =
      RealComplexification.conj (V := realCoordinates ⊗[ℝ] V)
        ((C.coaction.baseChange ℂ) x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero,LinearEquiv.map_zero]
    | add x y hx hy => simp only [LinearMap.map_add,LinearEquiv.map_add,hx,hy]
    | tmul z v => simp only [RealComplexification.conj_tmul,LinearMap.baseChange_tmul]
  rw [hx,realRepresentationTensorComplexificationEquiv_conjugation]
  rfl

theorem nativeCoaction_rTensor_square (t : realCoordinates ⊗[ℝ] V) :
    (Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor
      (RealComplexification.Carrier V) (realRepresentationTensorEmbedding t) =
    representationLeftTripleEmbedding (realCoordinateComul.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.rTensor_tmul,representationLeftTripleEmbedding_tmul,
      realRepresentationTensorEmbedding_tmul,realCoordinateTensorEmbedding_comul]

theorem nativeCoaction_lTensor_square (t : realCoordinates ⊗[ℝ] V) :
    C.nativeCoaction.lTensor CoordinateAlgebra (realRepresentationTensorEmbedding t) =
    representationRightTripleEmbedding (C.coaction.lTensor realCoordinates t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [LinearMap.map_zero]
  | add x y hx hy => simp only [LinearMap.map_add,hx,hy]
  | tmul a v =>
    simp only [LinearMap.lTensor_tmul,representationRightTripleEmbedding_tmul,
      realRepresentationTensorEmbedding_tmul,C.nativeCoaction_realEmbedding]

theorem nativeCoaction_coassoc_realEmbedding (v : V) :
    TensorProduct.assoc ℂ CoordinateAlgebra CoordinateAlgebra (RealComplexification.Carrier V)
      ((Coalgebra.comul (R := ℂ) (A := CoordinateAlgebra)).rTensor
        (RealComplexification.Carrier V) (C.nativeCoaction (RealComplexification.realEmbedding V v))) =
    C.nativeCoaction.lTensor CoordinateAlgebra
      (C.nativeCoaction (RealComplexification.realEmbedding V v)) := by
  rw [C.nativeCoaction_realEmbedding,nativeCoaction_rTensor_square,
    ←representationTripleEmbedding_assoc,C.nativeCoaction_lTensor_square]
  exact congrArg representationRightTripleEmbedding (LinearMap.congr_fun C.coassoc v)

end RealComodule
end CodexAIGC.MixedHodge.ComplexDeligneTorus

