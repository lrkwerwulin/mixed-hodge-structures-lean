import CodexAIGCNativeGodementFamilyGlobalSections
import CodexAIGCNativeGodementFamilyInjectives
import CodexAIGCDerivedAcyclicImageCriterion
import CodexAIGCNativeGodementResolutionComplex

/-! Actual: actual right-derived global sections vanish on every
actual Godement resolution term, by the exact product-skyscraper family
functor and the actual exact module product of its global sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

theorem higherGlobalSections_familySkyscraper_zero (A : ModuleFamily R X) (n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).obj
      ((familySkyscraperFunctor R X).obj A)) := by
  letI : (NativeModuleSheaves.nativeGlobalSections R X).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact AcyclicResolution.higherDerived_image_zero (familySkyscraperFunctor R X)
    (NativeModuleSheaves.nativeGlobalSections R X) A n

theorem higherGlobalSections_degreeZero_zero (A : SheafCategory R X) (n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).obj
      ((degreeZeroFunctor R X).obj A)) :=
  (higherGlobalSections_familySkyscraper_zero R X ((allStalksFunctor R X).obj A) n).of_iso
    (((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).mapIso
      ((familyDegreeZeroIso R X).app A)).symm)

theorem higherGlobalSections_resolutionTerm_zero (A : SheafCategory R X) (j n : ℕ) :
    IsZero ((NativeModuleSheaves.nativeDerivedGlobalSections R X (n+1)).obj
      (((resolutionFunctor R X).obj A).X j)) :=
  higherGlobalSections_degreeZero_zero R X ((quotientIterFunctor R X j).obj A) n

end CodexAIGC.MixedHodge.NativeGodement

