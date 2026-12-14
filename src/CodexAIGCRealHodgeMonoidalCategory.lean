import CodexAIGCRealHodgeTensorUnit


import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Algebra.Module.ULift

/-! Actual monoidal structure on finite dimensional multiweight real Hodge structures. -/
noncomputable section
universe u
open scoped TensorProduct
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealHodgeCat

@[simp] theorem category_comp_linear {X Y Z : RealHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).linear = g.linear.comp f.linear := rfl

@[simp] theorem category_id_linear (X : RealHodgeCat.{u}) :
    (𝟙 X : X ⟶ X).linear = LinearMap.id := rfl

@[simp] theorem ulift_real_smul_one (q : ULift.{u} ℝ) :
    q.down • (ULift.up (1 : ℝ) : ULift.{u} ℝ) = q := by
  apply ULift.ext
  change q.down * 1 = q.down
  exact mul_one _

/-- The bundled actual real tensor product. -/
def tensorObject (X Y : RealHodgeCat.{u}) : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (X.carrier ⊗[ℝ] Y.carrier)
  hodge := X.hodge.tensor Y.hodge

/-- A universe-compatible copy of the actual real Tate unit R(0). -/
def tensorUnitObject : RealHodgeCat.{u} where
  carrier := ModuleCat.of ℝ (ULift.{u} ℝ)
  hodge := RealHodgeStructure.concentratedZero (ULift.{u} ℝ)

def tensorAssociator (X Y Z : RealHodgeCat.{u}) :
    tensorObject (tensorObject X Y) Z ≅ tensorObject X (tensorObject Y Z) where
  hom := RealHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge
  inv := RealHodgeMorphism.tensorAssocInv X.hodge Y.hodge Z.hodge
  hom_inv_id := by apply RealHodgeMorphism.linear_ext; dsimp [tensorObject]; ext x y z; rfl
  inv_hom_id := by apply RealHodgeMorphism.linear_ext; dsimp [tensorObject]; ext x y z; rfl

def tensorLeftUnitor (X : RealHodgeCat.{u}) : tensorObject tensorUnitObject X ≅ X where
  hom := (RealHodgeMorphism.tensorLid X.hodge).comp
    (RealHodgeMorphism.unitDown.tensor (RealHodgeMorphism.id X.hodge))
  inv := (RealHodgeMorphism.unitUp.tensor (RealHodgeMorphism.id X.hodge)).comp
    (RealHodgeMorphism.tensorLidInv X.hodge)
  hom_inv_id := by
    apply RealHodgeMorphism.linear_ext
    simp only [category_comp_linear, category_id_linear]
    dsimp [tensorObject, tensorUnitObject]
    ext q x
    simp [RealHodgeMorphism.tensor, RealHodgeMorphism.ofTensor, RealHodgeMorphism.comp, RealHodgeMorphism.id,
      RealHodgeMorphism.tensorLid, RealHodgeMorphism.tensorLidInv,
      RealHodgeMorphism.unitDown, RealHodgeMorphism.unitUp, RealHodgeMorphism.equivInverse]
    change (q.down • (ULift.up (1 : ℝ) : ULift.{u} ℝ)) ⊗ₜ[ℝ] x = q ⊗ₜ[ℝ] x
    rw [ulift_real_smul_one]
  inv_hom_id := by
    apply RealHodgeMorphism.linear_ext
    simp only [category_comp_linear, category_id_linear]
    apply LinearMap.ext
    intro x
    change (TensorProduct.lid ℝ X.carrier)
      (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap LinearMap.id
        (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap LinearMap.id
          (1 ⊗ₜ[ℝ] x))) = x
    simp

def tensorRightUnitor (X : RealHodgeCat.{u}) : tensorObject X tensorUnitObject ≅ X where
  hom := (RealHodgeMorphism.tensorRid X.hodge).comp
    ((RealHodgeMorphism.id X.hodge).tensor RealHodgeMorphism.unitDown)
  inv := ((RealHodgeMorphism.id X.hodge).tensor RealHodgeMorphism.unitUp).comp
    (RealHodgeMorphism.tensorRidInv X.hodge)
  hom_inv_id := by
    apply RealHodgeMorphism.linear_ext
    simp only [category_comp_linear, category_id_linear]
    dsimp [tensorObject, tensorUnitObject]
    ext x q
    simp [RealHodgeMorphism.tensor, RealHodgeMorphism.ofTensor, RealHodgeMorphism.comp, RealHodgeMorphism.id,
      RealHodgeMorphism.tensorRid, RealHodgeMorphism.tensorRidInv,
      RealHodgeMorphism.tensorLid, RealHodgeMorphism.tensorComm,
      RealHodgeMorphism.unitDown, RealHodgeMorphism.unitUp, RealHodgeMorphism.equivInverse,
      ← TensorProduct.tmul_smul]
  inv_hom_id := by
    apply RealHodgeMorphism.linear_ext
    simp only [category_comp_linear, category_id_linear]
    apply LinearMap.ext
    intro x
    change (TensorProduct.rid ℝ X.carrier)
      (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).toLinearMap
        (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℝ ≃ₗ[ℝ] ℝ).symm.toLinearMap
          (x ⊗ₜ[ℝ] (1 : ℝ)))) = x
    simp

instance realMonoidalStruct : MonoidalCategoryStruct RealHodgeCat.{u} where
  tensorObj := tensorObject
  tensorHom := RealHodgeMorphism.tensor
  whiskerLeft X {_ _} f := (RealHodgeMorphism.id X.hodge).tensor f
  whiskerRight {_ _} f Y := f.tensor (RealHodgeMorphism.id Y.hodge)
  tensorUnit := tensorUnitObject
  associator := tensorAssociator
  leftUnitor := tensorLeftUnitor
  rightUnitor := tensorRightUnitor

instance : MonoidalCategory RealHodgeCat.{u} where
  toMonoidalCategoryStruct := realMonoidalStruct
  tensorHom_def := by
    intro X Y Z T f g
    change f.tensor g = ((RealHodgeMorphism.id Y.hodge).tensor g).comp
      (f.tensor (RealHodgeMorphism.id Z.hodge))
    apply RealHodgeMorphism.linear_ext
    ext x z
    rfl
  id_tensorHom_id := by
    intro X Y
    apply RealHodgeMorphism.linear_ext; change (_ : X.carrier ⊗[ℝ] Y.carrier →ₗ[ℝ] _) = _; ext x y; rfl
  tensorHom_comp_tensorHom := by
    intro X Y Z X' Y' Z' f g f' g'
    change (f'.tensor g').comp (f.tensor g) = (f'.comp f).tensor (g'.comp g)
    apply RealHodgeMorphism.linear_ext; ext x y; rfl
  whiskerLeft_id := by intro X Y; apply RealHodgeMorphism.linear_ext; change (_ : X.carrier ⊗[ℝ] Y.carrier →ₗ[ℝ] _) = _; ext x y; rfl
  id_whiskerRight := by intro X Y; apply RealHodgeMorphism.linear_ext; change (_ : X.carrier ⊗[ℝ] Y.carrier →ₗ[ℝ] _) = _; ext x y; rfl
  associator_naturality := by
    intro X Y Z X' Y' Z' f g h
    change (RealHodgeMorphism.tensorAssoc X'.hodge Y'.hodge Z'.hodge).comp ((f.tensor g).tensor h) = (f.tensor (g.tensor h)).comp (RealHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge)
    apply RealHodgeMorphism.linear_ext; ext x y z; rfl
  leftUnitor_naturality := by
    intro X Y f
    change (tensorLeftUnitor Y).hom.comp
      ((RealHodgeMorphism.id tensorUnitObject.hodge).tensor f) = f.comp (tensorLeftUnitor X).hom
    apply RealHodgeMorphism.linear_ext
    dsimp [tensorObject, tensorUnitObject]
    ext q x
    change q.down • f.linear x = f.linear (q.down • x)
    exact (f.linear.map_smul q.down x).symm
  rightUnitor_naturality := by
    intro X Y f
    change (tensorRightUnitor Y).hom.comp
      (f.tensor (RealHodgeMorphism.id tensorUnitObject.hodge)) = f.comp (tensorRightUnitor X).hom
    apply RealHodgeMorphism.linear_ext
    dsimp [tensorObject, tensorUnitObject]
    ext x q
    change q.down • f.linear x = f.linear (q.down • x)
    exact (f.linear.map_smul q.down x).symm
  pentagon := by
    intro W X Y Z
    change ((RealHodgeMorphism.id W.hodge).tensor (RealHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge)).comp ((RealHodgeMorphism.tensorAssoc W.hodge (X.hodge.tensor Y.hodge) Z.hodge).comp ((RealHodgeMorphism.tensorAssoc W.hodge X.hodge Y.hodge).tensor (RealHodgeMorphism.id Z.hodge))) = (RealHodgeMorphism.tensorAssoc W.hodge X.hodge (Y.hodge.tensor Z.hodge)).comp (RealHodgeMorphism.tensorAssoc (W.hodge.tensor X.hodge) Y.hodge Z.hodge)
    apply RealHodgeMorphism.linear_ext; ext w x y z; rfl
  triangle := by
    intro X Y
    change ((RealHodgeMorphism.id X.hodge).tensor (tensorLeftUnitor Y).hom).comp
      (tensorAssociator X tensorUnitObject Y).hom =
      (tensorRightUnitor X).hom.tensor (RealHodgeMorphism.id Y.hodge)
    apply RealHodgeMorphism.linear_ext
    dsimp [tensorObject, tensorUnitObject]
    ext x q y
    change x ⊗ₜ[ℝ] (q.down • y) = (q.down • x) ⊗ₜ[ℝ] y
    exact (TensorProduct.smul_tmul q.down x y).symm
end CodexAIGC.MixedHodge.RealHodgeCat
