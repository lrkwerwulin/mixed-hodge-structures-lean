import CodexAIGCMixedMonoidalCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! Actual symmetric monoidal category of finite dimensional rational MHS. -/
noncomputable section
universe u
open scoped TensorProduct
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.MixedHodgeCat

def tensorBraiding (X Y : MixedHodgeCat.{u}) : tensorObject X Y ≅ tensorObject Y X where
  hom := MixedHodgeMorphism.tensorComm X.hodge Y.hodge
  inv := MixedHodgeMorphism.tensorComm Y.hodge X.hodge
  hom_inv_id := MixedHodgeMorphism.tensorComm_comp _ _
  inv_hom_id := MixedHodgeMorphism.tensorComm_comp _ _

instance : SymmetricCategory MixedHodgeCat.{u} where
  braiding := tensorBraiding
  braiding_naturality_right := by
    intro X Y Z f
    change (MixedHodgeMorphism.tensorComm X.hodge Z.hodge).comp
      ((MixedHodgeMorphism.id X.hodge).tensor f) =
      (f.tensor (MixedHodgeMorphism.id X.hodge)).comp
        (MixedHodgeMorphism.tensorComm X.hodge Y.hodge)
    exact MixedHodgeMorphism.tensorComm_naturality _ _
  braiding_naturality_left := by
    intro X Y f Z
    change (MixedHodgeMorphism.tensorComm Y.hodge Z.hodge).comp
      (f.tensor (MixedHodgeMorphism.id Z.hodge)) =
      ((MixedHodgeMorphism.id Z.hodge).tensor f).comp
        (MixedHodgeMorphism.tensorComm X.hodge Z.hodge)
    exact MixedHodgeMorphism.tensorComm_naturality _ _
  hexagon_forward := by
    intro X Y Z
    change (MixedHodgeMorphism.tensorAssoc Y.hodge Z.hodge X.hodge).comp
      ((MixedHodgeMorphism.tensorComm X.hodge (Y.hodge.tensor Z.hodge)).comp
        (MixedHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge)) =
      ((MixedHodgeMorphism.id Y.hodge).tensor (MixedHodgeMorphism.tensorComm X.hodge Z.hodge)).comp
        ((MixedHodgeMorphism.tensorAssoc Y.hodge X.hodge Z.hodge).comp
          ((MixedHodgeMorphism.tensorComm X.hodge Y.hodge).tensor (MixedHodgeMorphism.id Z.hodge)))
    apply mixedHodgeMorphism_ext
    ext x y z
    rfl
  hexagon_reverse := by
    intro X Y Z
    change (MixedHodgeMorphism.tensorAssocInv Z.hodge X.hodge Y.hodge).comp
      ((MixedHodgeMorphism.tensorComm (X.hodge.tensor Y.hodge) Z.hodge).comp
        (MixedHodgeMorphism.tensorAssocInv X.hodge Y.hodge Z.hodge)) =
      ((MixedHodgeMorphism.tensorComm X.hodge Z.hodge).tensor (MixedHodgeMorphism.id Y.hodge)).comp
        ((MixedHodgeMorphism.tensorAssocInv X.hodge Z.hodge Y.hodge).comp
          ((MixedHodgeMorphism.id X.hodge).tensor (MixedHodgeMorphism.tensorComm Y.hodge Z.hodge)))
    apply mixedHodgeMorphism_ext
    ext x y z
    rfl
  symmetry := by
    intro X Y
    exact MixedHodgeMorphism.tensorComm_comp X.hodge Y.hodge
end CodexAIGC.MixedHodge.MixedHodgeCat
