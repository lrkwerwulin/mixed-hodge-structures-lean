import CodexAIGCNativeBoundedBelowResolutionFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-! Prepared and unverified: additivity of the actual chosen K-injective
replacement functor follows from its derived hom-set comparison, not from
an assumed additive choice of raw replacements. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

instance nativeBoundedBelowResolutionFunctor_additive :
    (nativeBoundedBelowResolutionFunctor R X).Additive where
  map_add := by
    intro K L f g
    change nativePlusInjectiveHomotopyMap R X (f + g) =
      nativePlusInjectiveHomotopyMap R X f + nativePlusInjectiveHomotopyMap R X g
    apply (CochainComplex.IsKInjective.Qh_map_bijective _
      (nativePlusInjectiveComplex R X L)).injective
    rw [CategoryTheory.Functor.map_add, nativePlusInjectiveHomotopyMap_Qh,
      nativePlusInjectiveHomotopyMap_Qh, nativePlusInjectiveHomotopyMap_Qh]
    change (nativePlusReplacementDerivedIso R X K).inv ≫
      DerivedCategory.Q.map (f.hom + g.hom) ≫
      (nativePlusReplacementDerivedIso R X L).hom = _
    simp [CategoryTheory.Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

instance nativeBoundedBelowGlobalSectionsFunctor_additive :
    (nativeBoundedBelowGlobalSectionsFunctor R X).Additive := by
  unfold nativeBoundedBelowGlobalSectionsFunctor
  infer_instance

end CodexAIGC.MixedHodge.NativeModuleSheaves