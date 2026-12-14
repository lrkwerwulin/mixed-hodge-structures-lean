import CodexAIGCHodgeCategories
import CodexAIGCMixedTensorUnit
import CodexAIGCMixedHom
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Algebra.Module.ULift

/-! Actual monoidal structure on finite dimensional rational mixed Hodge structures. -/
noncomputable section
universe u
open scoped TensorProduct
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.MixedHodgeCat

@[simp] theorem category_comp_linear {X Y Z : MixedHodgeCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).linear = g.linear.comp f.linear := rfl

@[simp] theorem category_id_linear (X : MixedHodgeCat.{u}) :
    (𝟙 X : X ⟶ X).linear = LinearMap.id := rfl

@[simp] theorem ulift_rational_smul_one (q : ULift.{u} ℚ) :
    q.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ) = q := by
  apply ULift.ext
  change q.down * 1 = q.down
  exact mul_one _

/-- The bundled actual rational tensor product. -/
def tensorObject (X Y : MixedHodgeCat.{u}) : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (X.carrier ⊗[ℚ] Y.carrier)
  hodge := X.hodge.tensor Y.hodge

/-- A universe-compatible copy of the actual rational Tate unit Q(0). -/
def tensorUnitObject : MixedHodgeCat.{u} where
  carrier := ModuleCat.of ℚ (ULift.{u} ℚ)
  hodge := (rationalTateMixed 0).transport (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ)

def tensorAssociator (X Y Z : MixedHodgeCat.{u}) :
    tensorObject (tensorObject X Y) Z ≅ tensorObject X (tensorObject Y Z) where
  hom := MixedHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge
  inv := MixedHodgeMorphism.tensorAssocInv X.hodge Y.hodge Z.hodge
  hom_inv_id := MixedHodgeMorphism.tensorAssocInv_comp _ _ _
  inv_hom_id := MixedHodgeMorphism.tensorAssoc_comp_inv _ _ _

def tensorLeftUnitor (X : MixedHodgeCat.{u}) : tensorObject tensorUnitObject X ≅ X where
  hom := (MixedHodgeMorphism.tensorLid X.hodge).comp
    (((rationalTateMixed 0).transportMap ULift.moduleEquiv).tensor (MixedHodgeMorphism.id X.hodge))
  inv := (((rationalTateMixed 0).transportInv ULift.moduleEquiv).tensor (MixedHodgeMorphism.id X.hodge)).comp
    (MixedHodgeMorphism.tensorLidInv X.hodge)
  hom_inv_id := by
    apply mixedHodgeMorphism_ext
    simp only [category_comp_linear, category_id_linear]
    dsimp [tensorObject, tensorUnitObject]
    ext q x
    simp [MixedHodgeMorphism.comp, MixedHodgeMorphism.id,
      MixedHodgeMorphism.tensorLid, MixedHodgeMorphism.tensorLidInv,
      MixedHodgeStructure.transportMap, MixedHodgeStructure.transportInv]
    change (q.down • (ULift.up (1 : ℚ) : ULift.{u} ℚ)) ⊗ₜ[ℚ] x = q ⊗ₜ[ℚ] x
    rw [ulift_rational_smul_one]
  inv_hom_id := by
    apply mixedHodgeMorphism_ext
    simp only [category_comp_linear, category_id_linear]
    apply LinearMap.ext
    intro x
    change (TensorProduct.lid ℚ X.carrier)
      (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap LinearMap.id
        (TensorProduct.map (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap LinearMap.id
          (1 ⊗ₜ[ℚ] x))) = x
    simp

def tensorRightUnitor (X : MixedHodgeCat.{u}) : tensorObject X tensorUnitObject ≅ X where
  hom := (MixedHodgeMorphism.tensorRid X.hodge).comp
    ((MixedHodgeMorphism.id X.hodge).tensor ((rationalTateMixed 0).transportMap ULift.moduleEquiv))
  inv := ((MixedHodgeMorphism.id X.hodge).tensor ((rationalTateMixed 0).transportInv ULift.moduleEquiv)).comp
    (MixedHodgeMorphism.tensorRidInv X.hodge)
  hom_inv_id := by
    apply mixedHodgeMorphism_ext
    simp only [category_comp_linear, category_id_linear]
    dsimp [tensorObject, tensorUnitObject]
    ext x q
    simp [MixedHodgeMorphism.comp, MixedHodgeMorphism.id,
      MixedHodgeMorphism.tensorRid, MixedHodgeMorphism.tensorRidInv,
      MixedHodgeMorphism.tensorLid, MixedHodgeMorphism.tensorLidInv, MixedHodgeMorphism.tensorComm,
      MixedHodgeStructure.transportMap, MixedHodgeStructure.transportInv,
      ← TensorProduct.tmul_smul]
  inv_hom_id := by
    apply mixedHodgeMorphism_ext
    simp only [category_comp_linear, category_id_linear]
    apply LinearMap.ext
    intro x
    change (TensorProduct.rid ℚ X.carrier)
      (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).toLinearMap
        (TensorProduct.map LinearMap.id (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm.toLinearMap
          (x ⊗ₜ[ℚ] (1 : ℚ)))) = x
    simp

instance mixedMonoidalStruct : MonoidalCategoryStruct MixedHodgeCat.{u} where
  tensorObj := tensorObject
  tensorHom := MixedHodgeMorphism.tensor
  whiskerLeft X {_ _} f := (MixedHodgeMorphism.id X.hodge).tensor f
  whiskerRight {_ _} f Y := f.tensor (MixedHodgeMorphism.id Y.hodge)
  tensorUnit := tensorUnitObject
  associator := tensorAssociator
  leftUnitor := tensorLeftUnitor
  rightUnitor := tensorRightUnitor

instance : MonoidalCategory MixedHodgeCat.{u} where
  toMonoidalCategoryStruct := mixedMonoidalStruct
  tensorHom_def := by
    intro X Y Z T f g
    change f.tensor g = ((MixedHodgeMorphism.id Y.hodge).tensor g).comp
      (f.tensor (MixedHodgeMorphism.id Z.hodge))
    apply mixedHodgeMorphism_ext
    ext x z
    rfl
  id_tensorHom_id := by
    intro X Y
    exact MixedHodgeMorphism.tensor_id _ _
  tensorHom_comp_tensorHom := by
    intro X Y Z X' Y' Z' f g f' g'
    exact (MixedHodgeMorphism.tensor_comp f g f' g').symm
  whiskerLeft_id := by intro X Y; exact MixedHodgeMorphism.tensor_id _ _
  id_whiskerRight := by intro X Y; exact MixedHodgeMorphism.tensor_id _ _
  associator_naturality := by
    intro X Y Z X' Y' Z' f g h
    exact MixedHodgeMorphism.tensorAssoc_naturality f g h
  leftUnitor_naturality := by
    intro X Y f
    change (tensorLeftUnitor Y).hom.comp
      ((MixedHodgeMorphism.id tensorUnitObject.hodge).tensor f) = f.comp (tensorLeftUnitor X).hom
    apply mixedHodgeMorphism_ext
    dsimp [tensorObject, tensorUnitObject]
    ext q x
    change q.down • f.linear x = f.linear (q.down • x)
    exact (f.linear.map_smul q.down x).symm
  rightUnitor_naturality := by
    intro X Y f
    change (tensorRightUnitor Y).hom.comp
      (f.tensor (MixedHodgeMorphism.id tensorUnitObject.hodge)) = f.comp (tensorRightUnitor X).hom
    apply mixedHodgeMorphism_ext
    dsimp [tensorObject, tensorUnitObject]
    ext x q
    change q.down • f.linear x = f.linear (q.down • x)
    exact (f.linear.map_smul q.down x).symm
  pentagon := by
    intro W X Y Z
    exact (MixedHodgeMorphism.tensorAssoc_pentagon W.hodge X.hodge Y.hodge Z.hodge).symm
  triangle := by
    intro X Y
    change ((MixedHodgeMorphism.id X.hodge).tensor (tensorLeftUnitor Y).hom).comp
      (tensorAssociator X tensorUnitObject Y).hom =
      (tensorRightUnitor X).hom.tensor (MixedHodgeMorphism.id Y.hodge)
    apply mixedHodgeMorphism_ext
    dsimp [tensorObject, tensorUnitObject]
    ext x q y
    change x ⊗ₜ[ℚ] (q.down • y) = (q.down • x) ⊗ₜ[ℚ] y
    exact (TensorProduct.smul_tmul q.down x y).symm
end CodexAIGC.MixedHodge.MixedHodgeCat
