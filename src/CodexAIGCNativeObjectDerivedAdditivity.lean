import CodexAIGCInjectiveResolutionAdditivity
import CodexAIGCNativeModuleDerivedGlobalSections

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance nativeObjectDerivedGlobalSections_additive (n : ℕ) :
    (nativeDerivedGlobalSections R X n).Additive := by
  letI : (injectiveResolutions (ModuleSheaf R X)).Additive :=
    { map_add := by
        intro S T f g
        exact AcyclicResolution.injectiveResolutions_map_add _ f g }
  unfold nativeDerivedGlobalSections Functor.rightDerived Functor.rightDerivedToHomotopyCategory
  infer_instance


end CodexAIGC.MixedHodge.NativeModuleSheaves
