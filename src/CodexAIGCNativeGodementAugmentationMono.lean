import CodexAIGCNativeGodementDegreeZero
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! Genuine Godement augmentation is monomorphic, by the
actual stalk/skyscraper triangle identity and the native stalk criterion.
Native skyscrapers preserve injectives because stalks preserve monomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance augmentation_app_mono (A : SheafCategory R X) :
    Mono ((augmentation R X).app A) := by
  apply (TopCat.Presheaf.mono_iff_stalk_mono _).mpr
  intro x
  let L := TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x
  have htriangle :
      L.map ((augmentation R X).app A) ≫
        (L.map ((projection R X x).app A) ≫ adj.counit.app (L.obj A)) = 𝟙 _ := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
      augmentation_projection_app]
    exact adj.left_triangle_components A
  exact mono_of_mono_fac htriangle

instance augmentation_mono : Mono (augmentation R X) :=
  (NatTrans.mono_iff_mono_app _).mpr (fun A => augmentation_app_mono R X A)

instance skyscraper_preservesInjectives (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (stalkSkyscraperSheafAdjunction (C := ModuleCat.{u} R) x)

end CodexAIGC.MixedHodge.NativeGodement
