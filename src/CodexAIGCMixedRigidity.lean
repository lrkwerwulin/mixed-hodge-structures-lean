import CodexAIGCMixedSymmetricCategory
import CodexAIGCHodgeClassesFunctor
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-! Derived rigidity of the actual rational mixed Hodge tensor category. -/
noncomputable section
universe u
open scoped TensorProduct
open Module
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge

section Coevaluation
variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- The canonical identity tensor is the ordinary finite-dimensional coevaluation tensor. -/
theorem identityTensor_coevaluation :
    (TensorProduct.comm ℚ (Module.Dual ℚ V) V) ((dualTensorHomEquiv ℚ V V).symm LinearMap.id) =
      _root_.coevaluation ℚ V 1 := by
  apply (TensorProduct.comm ℚ V (Module.Dual ℚ V)).injective
  simp only [TensorProduct.comm_comm]
  apply (dualTensorHomEquiv ℚ V V).injective
  rw [LinearEquiv.apply_symm_apply, _root_.coevaluation_apply_one, map_sum, map_sum]
  apply LinearMap.ext
  intro x
  simp only [TensorProduct.comm_tmul, dualTensorHomEquiv, dualTensorHomEquivOfBasis_apply,
    LinearMap.sum_apply, dualTensorHom_apply, LinearMap.id_apply]
  exact (Basis.ofVectorSpace ℚ V).sum_repr x |>.symm

/-- Coevaluation is obtained from the actual Hom Hodge class of the identity. -/
def MixedHodgeStructure.coevaluation (H : MixedHodgeStructure V) :
    MixedHodgeMorphism (rationalTateMixed 0) (H.tensor H.dual) :=
  (MixedHodgeMorphism.tensorComm H.dual H).comp
    (((H.dual.tensor H).transportMap (dualTensorHomEquiv ℚ V V).symm).comp
      ((H.hom H).hodgeClassMorphism ((H.homHodgeClassesEquiv H) (MixedHodgeMorphism.id H))))

@[simp] theorem MixedHodgeStructure.coevaluation_linear (H : MixedHodgeStructure V) :
    H.coevaluation.linear = _root_.coevaluation ℚ V := by
  apply LinearMap.ext_ring
  dsimp only [MixedHodgeStructure.coevaluation, MixedHodgeMorphism.comp,
    MixedHodgeMorphism.tensorComm, MixedHodgeStructure.transportMap,
    MixedHodgeStructure.hodgeClassMorphism, MixedHodgeStructure.homHodgeClassesEquiv,
    MixedHodgeMorphism.id]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
  exact identityTensor_coevaluation

/-- First actual mixed Hodge evaluation/coevaluation triangle. -/
theorem MixedHodgeStructure.coevaluation_evaluation (H : MixedHodgeStructure V) :
    ((H.evaluation).tensor (MixedHodgeMorphism.id H.dual)).comp
      ((MixedHodgeMorphism.tensorAssocInv H.dual H H.dual).comp
        ((MixedHodgeMorphism.id H.dual).tensor H.coevaluation)) =
    (MixedHodgeMorphism.tensorLidInv H.dual).comp (MixedHodgeMorphism.tensorRid H.dual) := by
  apply MixedHodgeMorphism.linear_ext
  simp only [MixedHodgeMorphism.comp, MixedHodgeMorphism.tensor_linear,
    MixedHodgeMorphism.tensorAssocInv_linear, H.coevaluation_linear, H.evaluation_linear,
    MixedHodgeMorphism.tensorLidInv_linear, MixedHodgeMorphism.tensorRid_linear]
  exact _root_.contractLeft_assoc_coevaluation ℚ V

/-- Second actual mixed Hodge evaluation/coevaluation triangle. -/
theorem MixedHodgeStructure.evaluation_coevaluation (H : MixedHodgeStructure V) :
    ((MixedHodgeMorphism.id H).tensor H.evaluation).comp
      ((MixedHodgeMorphism.tensorAssoc H H.dual H).comp
        (H.coevaluation.tensor (MixedHodgeMorphism.id H))) =
    (MixedHodgeMorphism.tensorRidInv H).comp (MixedHodgeMorphism.tensorLid H) := by
  apply MixedHodgeMorphism.linear_ext
  simp only [MixedHodgeMorphism.comp, MixedHodgeMorphism.tensor_linear,
    H.coevaluation_linear, H.evaluation_linear,
    MixedHodgeMorphism.tensorRidInv_linear, MixedHodgeMorphism.tensorLid_linear]
  exact _root_.contractLeft_assoc_coevaluation' ℚ V
end Coevaluation
namespace MixedHodgeCat
open CategoryTheory

def dualObject (X : MixedHodgeCat.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (Module.Dual ℚ X.carrier)
  hodge := X.hodge.dual

def rigidCoevaluation (X : MixedHodgeCat.{u}) : tensorUnitObject ⟶ tensorObject X (dualObject X) :=
  X.hodge.coevaluation.comp ((rationalTateMixed 0).transportMap ULift.moduleEquiv)

def rigidEvaluation (X : MixedHodgeCat.{u}) : tensorObject (dualObject X) X ⟶ tensorUnitObject :=
  ((rationalTateMixed 0).transportInv ULift.moduleEquiv).comp X.hodge.evaluation

@[simp] theorem rigidCoevaluation_linear (X : MixedHodgeCat.{u}) :
    (rigidCoevaluation X).linear = (_root_.coevaluation ℚ X.carrier).comp
      (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap := by
  change X.hodge.coevaluation.linear.comp _ = _
  rw [MixedHodgeStructure.coevaluation_linear]
  rfl

@[simp] theorem rigidEvaluation_linear (X : MixedHodgeCat.{u}) :
    (rigidEvaluation X).linear = (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap.comp
      (_root_.contractLeft ℚ X.carrier) := by
  change (((rationalTateMixed 0).transportInv ULift.moduleEquiv).linear).comp X.hodge.evaluation.linear = _
  rw [MixedHodgeStructure.evaluation_linear]
  rfl

private theorem tensorMap_comp_left {K A B C D : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    TensorProduct.map (g.comp f) (LinearMap.id : D →ₗ[K] D) =
      (TensorProduct.map g LinearMap.id).comp (TensorProduct.map f LinearMap.id) := by
  rw [← TensorProduct.map_comp]
  simp only [LinearMap.id_comp]

private theorem tensorMap_comp_right {K A B C D : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C) :
    TensorProduct.map (LinearMap.id : D →ₗ[K] D) (g.comp f) =
      (TensorProduct.map LinearMap.id g).comp (TensorProduct.map LinearMap.id f) := by
  rw [← TensorProduct.map_comp]
  simp only [LinearMap.id_comp]

instance mixedExactPairing (X : MixedHodgeCat.{u}) : ExactPairing X (dualObject X) where
  coevaluation' := rigidCoevaluation X
  evaluation' := rigidEvaluation X
  coevaluation_evaluation' := by
    change ((rigidEvaluation X).tensor (MixedHodgeMorphism.id (dualObject X).hodge)).comp
      ((MixedHodgeMorphism.tensorAssocInv (dualObject X).hodge X.hodge (dualObject X).hodge).comp
        ((MixedHodgeMorphism.id (dualObject X).hodge).tensor (rigidCoevaluation X))) =
      (tensorLeftUnitor (dualObject X)).inv.comp (tensorRightUnitor (dualObject X)).hom
    apply mixedHodgeMorphism_ext
    simp only [MixedHodgeMorphism.comp, MixedHodgeMorphism.tensor_linear,
      MixedHodgeMorphism.tensorAssocInv_linear]
    change (TensorProduct.map (rigidEvaluation X).linear LinearMap.id).comp
      ((TensorProduct.assoc ℚ (Module.Dual ℚ X.carrier) X.carrier (Module.Dual ℚ X.carrier)).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id (rigidCoevaluation X).linear)) = _
    rw [rigidEvaluation_linear, rigidCoevaluation_linear, tensorMap_comp_left, tensorMap_comp_right]
    have ht := _root_.contractLeft_assoc_coevaluation ℚ X.carrier
    change (TensorProduct.map (contractLeft ℚ X.carrier) LinearMap.id).comp
      ((TensorProduct.assoc ℚ (Module.Dual ℚ X.carrier) X.carrier (Module.Dual ℚ X.carrier)).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id (_root_.coevaluation ℚ X.carrier))) = _ at ht
    change (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap LinearMap.id).comp
      (((TensorProduct.map (contractLeft ℚ X.carrier) LinearMap.id).comp
        ((TensorProduct.assoc ℚ (Module.Dual ℚ X.carrier) X.carrier (Module.Dual ℚ X.carrier)).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id (_root_.coevaluation ℚ X.carrier)))).comp
            (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap)) = _
    rw [ht]
    dsimp [tensorLeftUnitor, tensorRightUnitor, MixedHodgeMorphism.comp,
      MixedHodgeStructure.transportMap, MixedHodgeStructure.transportInv]
    ext f q
    simp [MixedHodgeMorphism.tensorRid, MixedHodgeMorphism.tensorLid,
      MixedHodgeMorphism.tensorComm, MixedHodgeMorphism.id, MixedHodgeMorphism.comp, LinearMap.coe_comp]
    change (q.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ)) ⊗ₜ[ℚ] f =
      (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap LinearMap.id)
        ((1 : ℚ) ⊗ₜ[ℚ] (q.down • f))
    simp
    exact congrArg (fun r : ULift.{u} ℚ => r ⊗ₜ[ℚ] f) (ulift_rational_smul_one q).symm
  evaluation_coevaluation' := by
    change ((MixedHodgeMorphism.id X.hodge).tensor (rigidEvaluation X)).comp
      ((MixedHodgeMorphism.tensorAssoc X.hodge (dualObject X).hodge X.hodge).comp
        ((rigidCoevaluation X).tensor (MixedHodgeMorphism.id X.hodge))) =
      (tensorRightUnitor X).inv.comp (tensorLeftUnitor X).hom
    apply mixedHodgeMorphism_ext
    change (TensorProduct.map LinearMap.id (rigidEvaluation X).linear).comp
      ((TensorProduct.assoc ℚ X.carrier (Module.Dual ℚ X.carrier) X.carrier).toLinearMap.comp
        (TensorProduct.map (rigidCoevaluation X).linear LinearMap.id)) = _
    rw [rigidEvaluation_linear, rigidCoevaluation_linear, tensorMap_comp_right, tensorMap_comp_left]
    have ht := _root_.contractLeft_assoc_coevaluation' ℚ X.carrier
    change (TensorProduct.map LinearMap.id (contractLeft ℚ X.carrier)).comp
      ((TensorProduct.assoc ℚ X.carrier (Module.Dual ℚ X.carrier) X.carrier).toLinearMap.comp
        (TensorProduct.map (_root_.coevaluation ℚ X.carrier) LinearMap.id)) = _ at ht
    change (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap).comp
      (((TensorProduct.map LinearMap.id (contractLeft ℚ X.carrier)).comp
        ((TensorProduct.assoc ℚ X.carrier (Module.Dual ℚ X.carrier) X.carrier).toLinearMap.comp
          (TensorProduct.map (_root_.coevaluation ℚ X.carrier) LinearMap.id))).comp
            (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap LinearMap.id)) = _
    rw [ht]
    dsimp [tensorLeftUnitor, tensorRightUnitor, MixedHodgeMorphism.comp,
      MixedHodgeStructure.transportMap, MixedHodgeStructure.transportInv]
    ext q x
    simp [MixedHodgeMorphism.tensorRidInv, MixedHodgeMorphism.tensorLidInv,
      MixedHodgeMorphism.tensorComm, MixedHodgeMorphism.id, MixedHodgeMorphism.comp, LinearMap.coe_comp]
    change (q.down • x) ⊗ₜ[ℚ] (ULift.up (1 : ℚ) : ULift.{u} ℚ) =
      (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap)
        ((q.down • x) ⊗ₜ[ℚ] (1 : ℚ))
    simp

instance mixedHasRightDual (X : MixedHodgeCat.{u}) : HasRightDual X where
  rightDual := dualObject X
  exact := mixedExactPairing X

instance mixedRightRigid : RightRigidCategory MixedHodgeCat.{u} where
  rightDual := mixedHasRightDual

instance mixedRigid : RigidCategory MixedHodgeCat.{u} := BraidedCategory.rigidCategoryOfRightRigidCategory
end MixedHodgeCat
end CodexAIGC.MixedHodge

