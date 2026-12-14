import CodexAIGCNativeModuleSheafResolutions
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Skyscraper
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! The actual degree-zero Godement functor is the product of
native skyscraper sheaves of the actual stalks. Its augmentation is the
product of the genuine stalk/skyscraper adjunction units. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev SheafCategory := TopCat.Sheaf (ModuleCat.{u} R) X

def pointFunctor (x : X) : SheafCategory R X ⥤ SheafCategory R X :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x ⋙
    skyscraperSheafFunctor x

def pointUnit (x : X) : 𝟭 (SheafCategory R X) ⟶ pointFunctor R X x :=
  (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x).unit

def degreeZeroFunctor : SheafCategory R X ⥤ SheafCategory R X :=
  ∏ᶜ (pointFunctor R X)

def augmentation : 𝟭 (SheafCategory R X) ⟶ degreeZeroFunctor R X :=
  Pi.lift (pointUnit R X)

def projection (x : X) : degreeZeroFunctor R X ⟶ pointFunctor R X x :=
  Pi.π (pointFunctor R X) x

@[reassoc]
lemma augmentation_projection (x : X) :
    augmentation R X ≫ projection R X x = pointUnit R X x :=
  Pi.lift_π (pointUnit R X) x

@[reassoc]
lemma augmentation_projection_app (A : SheafCategory R X) (x : X) :
    (augmentation R X).app A ≫ (projection R X x).app A = (pointUnit R X x).app A :=
  NatTrans.congr_app (augmentation_projection R X x) A

end CodexAIGC.MixedHodge.NativeGodement
