import CodexAIGCRealHodgeEvaluationCoevaluation
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

noncomputable section
universe u
open scoped TensorProduct
open Module
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
namespace RealHodgeCat
open CategoryTheory

def dualObject (X : RealHodgeCat.{u}) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (Module.Dual ℝ X.carrier)
  hodge := X.hodge.dual

def rigidCoevaluation (X : RealHodgeCat.{u}) : tensorUnitObject ⟶ tensorObject X (dualObject X) :=
  X.hodge.coevaluation.comp RealHodgeMorphism.unitDown

def rigidEvaluation (X : RealHodgeCat.{u}) : tensorObject (dualObject X) X ⟶ tensorUnitObject :=
  RealHodgeMorphism.unitUp.comp X.hodge.evaluation

@[simp] theorem rigidCoevaluation_linear (X : RealHodgeCat.{u}) :
    (rigidCoevaluation X).linear = (_root_.coevaluation ℝ X.carrier).comp
      (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap := by
  change X.hodge.coevaluation.linear.comp _ = _
  rw [RealHodgeStructure.coevaluation_linear]
  rfl

@[simp] theorem rigidEvaluation_linear (X : RealHodgeCat.{u}) :
    (rigidEvaluation X).linear = (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap.comp
      (_root_.contractLeft ℝ X.carrier) := by
  change (RealHodgeMorphism.unitUp.linear).comp X.hodge.evaluation.linear = _
  rw [RealHodgeStructure.evaluation_linear]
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

instance realExactPairing (X : RealHodgeCat.{u}) : ExactPairing X (dualObject X) where
  coevaluation' := rigidCoevaluation X
  evaluation' := rigidEvaluation X
  coevaluation_evaluation' := by
    change ((rigidEvaluation X).tensor (RealHodgeMorphism.id (dualObject X).hodge)).comp
      ((RealHodgeMorphism.tensorAssocInv (dualObject X).hodge X.hodge (dualObject X).hodge).comp
        ((RealHodgeMorphism.id (dualObject X).hodge).tensor (rigidCoevaluation X))) =
      (tensorLeftUnitor (dualObject X)).inv.comp (tensorRightUnitor (dualObject X)).hom
    apply RealHodgeMorphism.linear_ext
    change (TensorProduct.map (rigidEvaluation X).linear LinearMap.id).comp
      ((TensorProduct.assoc ℝ (Module.Dual ℝ X.carrier) X.carrier (Module.Dual ℝ X.carrier)).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id (rigidCoevaluation X).linear)) = _
    rw [rigidEvaluation_linear, rigidCoevaluation_linear, tensorMap_comp_left, tensorMap_comp_right]
    have ht := _root_.contractLeft_assoc_coevaluation ℝ X.carrier
    change (TensorProduct.map (contractLeft ℝ X.carrier) LinearMap.id).comp
      ((TensorProduct.assoc ℝ (Module.Dual ℝ X.carrier) X.carrier (Module.Dual ℝ X.carrier)).symm.toLinearMap.comp
        (TensorProduct.map LinearMap.id (_root_.coevaluation ℝ X.carrier))) = _ at ht
    change (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap LinearMap.id).comp
      (((TensorProduct.map (contractLeft ℝ X.carrier) LinearMap.id).comp
        ((TensorProduct.assoc ℝ (Module.Dual ℝ X.carrier) X.carrier (Module.Dual ℝ X.carrier)).symm.toLinearMap.comp
          (TensorProduct.map LinearMap.id (_root_.coevaluation ℝ X.carrier)))).comp
            (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap)) = _
    rw [ht]
    dsimp [tensorLeftUnitor, tensorRightUnitor, RealHodgeMorphism.comp,
      RealHodgeMorphism.unitDown, RealHodgeMorphism.unitUp]
    ext f q
    simp [RealHodgeMorphism.tensor, RealHodgeMorphism.ofTensor, RealHodgeMorphism.tensorRid, RealHodgeMorphism.tensorLid,
      RealHodgeMorphism.tensorComm, RealHodgeMorphism.id, RealHodgeMorphism.comp, LinearMap.coe_comp]
    change (q.down • (ULift.up (1 : ℝ) : ULift.{u} ℝ)) ⊗ₜ[ℝ] f =
      (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap LinearMap.id)
        ((1 : ℝ) ⊗ₜ[ℝ] (q.down • f))
    simp
    exact congrArg (fun r : ULift.{u} ℝ => r ⊗ₜ[ℝ] f) (show q.down • (ULift.up (1 : ℝ) : ULift.{u} ℝ) = q from by apply ULift.ext; simp).symm
  evaluation_coevaluation' := by
    change ((RealHodgeMorphism.id X.hodge).tensor (rigidEvaluation X)).comp
      ((RealHodgeMorphism.tensorAssoc X.hodge (dualObject X).hodge X.hodge).comp
        ((rigidCoevaluation X).tensor (RealHodgeMorphism.id X.hodge))) =
      (tensorRightUnitor X).inv.comp (tensorLeftUnitor X).hom
    apply RealHodgeMorphism.linear_ext
    change (TensorProduct.map LinearMap.id (rigidEvaluation X).linear).comp
      ((TensorProduct.assoc ℝ X.carrier (Module.Dual ℝ X.carrier) X.carrier).toLinearMap.comp
        (TensorProduct.map (rigidCoevaluation X).linear LinearMap.id)) = _
    rw [rigidEvaluation_linear, rigidCoevaluation_linear, tensorMap_comp_right, tensorMap_comp_left]
    have ht := _root_.contractLeft_assoc_coevaluation' ℝ X.carrier
    change (TensorProduct.map LinearMap.id (contractLeft ℝ X.carrier)).comp
      ((TensorProduct.assoc ℝ X.carrier (Module.Dual ℝ X.carrier) X.carrier).toLinearMap.comp
        (TensorProduct.map (_root_.coevaluation ℝ X.carrier) LinearMap.id)) = _ at ht
    change (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap).comp
      (((TensorProduct.map LinearMap.id (contractLeft ℝ X.carrier)).comp
        ((TensorProduct.assoc ℝ X.carrier (Module.Dual ℝ X.carrier) X.carrier).toLinearMap.comp
          (TensorProduct.map (_root_.coevaluation ℝ X.carrier) LinearMap.id))).comp
            (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap LinearMap.id)) = _
    rw [ht]
    dsimp [tensorLeftUnitor, tensorRightUnitor, RealHodgeMorphism.comp,
      RealHodgeMorphism.unitDown, RealHodgeMorphism.unitUp]
    ext q x
    simp [RealHodgeMorphism.tensor, RealHodgeMorphism.equivInverse, RealHodgeMorphism.tensorRidInv, RealHodgeMorphism.id, LinearMap.coe_comp]
    change (q.down • x) ⊗ₜ[ℝ] (ULift.up (1 : ℝ) : ULift.{u} ℝ) =
      (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap)
        ((q.down • x) ⊗ₜ[ℝ] (1 : ℝ))
    simp

instance realHasRightDual (X : RealHodgeCat.{u}) : HasRightDual X where
  rightDual := dualObject X
  exact := realExactPairing X

instance realRightRigid : RightRigidCategory RealHodgeCat.{u} where
  rightDual := realHasRightDual

instance realRigid : RigidCategory RealHodgeCat.{u} := BraidedCategory.rigidCategoryOfRightRigidCategory
end RealHodgeCat
end CodexAIGC.MixedHodge

