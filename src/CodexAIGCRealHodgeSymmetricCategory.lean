import CodexAIGCRealHodgeMonoidalCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! Actual symmetric monoidal category of finite dimensional real Hodge structures. -/
noncomputable section
universe u
open scoped TensorProduct
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RealHodgeCat

def tensorBraiding (X Y : RealHodgeCat.{u}) : tensorObject X Y ≅ tensorObject Y X where
  hom := RealHodgeMorphism.tensorComm X.hodge Y.hodge
  inv := RealHodgeMorphism.tensorComm Y.hodge X.hodge
  hom_inv_id := by apply RealHodgeMorphism.linear_ext; dsimp [tensorObject]; ext x y; rfl
  inv_hom_id := by apply RealHodgeMorphism.linear_ext; dsimp [tensorObject]; ext x y; rfl

instance : SymmetricCategory RealHodgeCat.{u} where
  braiding := tensorBraiding
  braiding_naturality_right := by
    intro X Y Z f
    change (RealHodgeMorphism.tensorComm X.hodge Z.hodge).comp
      ((RealHodgeMorphism.id X.hodge).tensor f) =
      (f.tensor (RealHodgeMorphism.id X.hodge)).comp
        (RealHodgeMorphism.tensorComm X.hodge Y.hodge)
    apply RealHodgeMorphism.linear_ext; ext x y; rfl
  braiding_naturality_left := by
    intro X Y f Z
    change (RealHodgeMorphism.tensorComm Y.hodge Z.hodge).comp
      (f.tensor (RealHodgeMorphism.id Z.hodge)) =
      ((RealHodgeMorphism.id Z.hodge).tensor f).comp
        (RealHodgeMorphism.tensorComm X.hodge Z.hodge)
    apply RealHodgeMorphism.linear_ext; ext x y; rfl
  hexagon_forward := by
    intro X Y Z
    change (RealHodgeMorphism.tensorAssoc Y.hodge Z.hodge X.hodge).comp
      ((RealHodgeMorphism.tensorComm X.hodge (Y.hodge.tensor Z.hodge)).comp
        (RealHodgeMorphism.tensorAssoc X.hodge Y.hodge Z.hodge)) =
      ((RealHodgeMorphism.id Y.hodge).tensor (RealHodgeMorphism.tensorComm X.hodge Z.hodge)).comp
        ((RealHodgeMorphism.tensorAssoc Y.hodge X.hodge Z.hodge).comp
          ((RealHodgeMorphism.tensorComm X.hodge Y.hodge).tensor (RealHodgeMorphism.id Z.hodge)))
    apply RealHodgeMorphism.linear_ext
    ext x y z
    rfl
  hexagon_reverse := by
    intro X Y Z
    change (RealHodgeMorphism.tensorAssocInv Z.hodge X.hodge Y.hodge).comp
      ((RealHodgeMorphism.tensorComm (X.hodge.tensor Y.hodge) Z.hodge).comp
        (RealHodgeMorphism.tensorAssocInv X.hodge Y.hodge Z.hodge)) =
      ((RealHodgeMorphism.tensorComm X.hodge Z.hodge).tensor (RealHodgeMorphism.id Y.hodge)).comp
        ((RealHodgeMorphism.tensorAssocInv X.hodge Z.hodge Y.hodge).comp
          ((RealHodgeMorphism.id X.hodge).tensor (RealHodgeMorphism.tensorComm Y.hodge Z.hodge)))
    apply RealHodgeMorphism.linear_ext
    ext x y z
    rfl
  symmetry := by
    intro X Y
    change (RealHodgeMorphism.tensorComm Y.hodge X.hodge).comp (RealHodgeMorphism.tensorComm X.hodge Y.hodge) = RealHodgeMorphism.id (X.hodge.tensor Y.hodge)
    apply RealHodgeMorphism.linear_ext; ext x y; rfl
end CodexAIGC.MixedHodge.RealHodgeCat
