import CodexAIGCNativeFiniteFreeRestrictionInjectives
import CodexAIGCComparisonCohomology

/-! Actual flatness, rather than finite freeness, makes native sheaf
extension exact and coefficient restriction preserve injective objects. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma nativeFlatExtension_preservesFiniteLimits (hf : f.Flat) :
    PreservesFiniteLimits (extend X f) := by
  letI := extendScalars_preservesHomology f hf
  let hp : PreservesFiniteLimits (ModuleCat.extendScalars f) ∧
      PreservesFiniteColimits (ModuleCat.extendScalars f) :=
    ((Functor.exact_tfae (ModuleCat.extendScalars.{0,0,0} f)).out 2 3).mp
      (inferInstance : (ModuleCat.extendScalars.{0,0,0} f).PreservesHomology)
  letI := hp.1
  letI : PreservesFiniteLimits ((Functor.whiskeringRight (Opens X)ᵒᵖ
      (ModuleCat R) (ModuleCat S)).obj (ModuleCat.extendScalars f)) := ⟨fun J _ _ => by
    letI : PreservesLimitsOfShape J (ModuleCat.extendScalars f) := inferInstance
    infer_instance⟩
  unfold extend Sheaf.composeAndSheafify
  infer_instance

lemma nativeFlatExtension_preservesHomology (hf : f.Flat) :
    (extend X f).PreservesHomology := by
  letI := nativeFlatExtension_preservesFiniteLimits X f hf
  exact ((Functor.exact_tfae (extend X f)).out 3 2).mp
    (show PreservesFiniteLimits (extend X f) ∧ PreservesFiniteColimits (extend X f)
      from ⟨inferInstance, inferInstance⟩)

lemma nativeFlatRestriction_preservesInjectiveObjects (hf : f.Flat) :
    (restrict X f).PreservesInjectiveObjects := by
  letI := nativeFlatExtension_preservesFiniteLimits X f hf
  letI : (extend X f).PreservesMonomorphisms := by infer_instance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adjunction X f)

end CodexAIGC.MixedHodge.NativeSheafCoefficients