import CodexAIGCNativeGodementSkyscraperExactness
import CodexAIGCDerivedAcyclicImageCriterion
import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! Actual: higher actual right-derived sections of every native
single-point skyscraper module sheaf vanish, by genuine injective
resolution transport and exactness of its actual global sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance skyscraperGlobalSections_additive :
    (NativeModuleSheaves.nativeGlobalSections R X).Additive := by
  exact Functor.additive_of_preserves_binary_products _

instance skyscraperComposite_additive (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙
      NativeModuleSheaves.nativeGlobalSections R X).Additive := by
  letI := preservesFiniteLimits_of_natIso (skyscraperGlobalSectionsIso R X x).symm
  exact Functor.additive_of_preserves_binary_products _

instance skyscraper_globalSections_preservesHomology (x : X) :
    (skyscraperSheafFunctor (C := ModuleCat.{u} R) x ⋙
      NativeModuleSheaves.nativeGlobalSections R X).PreservesHomology := by
  let e := skyscraperGlobalSectionsIso R X x
  letI := preservesFiniteLimits_of_natIso e.symm
  letI := preservesFiniteColimits_of_natIso e.symm
  infer_instance

theorem higherGlobalSections_skyscraper_zero (x : X) (A : ModuleCat.{u} R) (n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).obj
      ((skyscraperSheafFunctor x).obj A)) := by
  letI : (NativeModuleSheaves.nativeGlobalSections R X).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact AcyclicResolution.higherDerived_image_zero (skyscraperSheafFunctor x)
    (NativeModuleSheaves.nativeGlobalSections R X) A n

end CodexAIGC.MixedHodge.NativeGodement

