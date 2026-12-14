import CodexAIGCNativeFiniteFreeSheafExtension
import CodexAIGCNativeSheafCoefficientComplexFunctors
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! Actual: restriction is genuinely exact; finite freeness
makes extension left exact, hence restriction preserves injectives by the
actual extension/restriction adjunction. No injectivity output is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictSheafificationIso :
    Sheaf.composeAndSheafify (Opens.grothendieckTopology X)
      (ModuleCat.restrictScalars.{0,0,0} f) ≅ restrict X f :=
  Functor.isoWhiskerLeft (restrict X f)
    (asIso (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat R)).counit)

instance restrict_isLeftAdjoint : (restrict X f).IsLeftAdjoint := by
  letI : (Sheaf.composeAndSheafify (Opens.grothendieckTopology X)
      (ModuleCat.restrictScalars.{0,0,0} f)).IsLeftAdjoint := inferInstance
  exact Functor.isLeftAdjoint_of_iso (restrictSheafificationIso X f)

instance restrict_preservesHomology : (restrict X f).PreservesHomology :=
  ((Functor.exact_tfae (restrict X f)).out 3 2).mp
    (show PreservesFiniteLimits (restrict X f) ∧ PreservesFiniteColimits (restrict X f)
      from ⟨inferInstance, inferInstance⟩)

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

lemma moduleExtension_preservesSmallLimits :
    PreservesLimitsOfSize.{0,0} (ModuleCat.extendScalars.{0,0,0} f) := by
  let T := ModuleCat.extendScalars.{0,0,0} f
  let U := ModuleCat.restrictScalars.{0,0,0} f
  letI : PreservesLimitsOfSize.{0,0}
      (FiniteFreeTensorRepresentation.tensorFunctor
        (R := R) (S := NativeFiniteFreeCoefficients.scalarModule f)) :=
    FiniteFreeTensorRepresentation.tensorFunctor_preservesLimits b
  letI : PreservesLimitsOfSize.{0,0} (T ⋙ U) :=
    preservesLimits_of_natIso (NativeFiniteFreeCoefficients.restrictedTensorNatIso f).symm
  letI : ReflectsLimitsOfSize.{0,0} U := reflectsLimits_of_reflectsIsomorphisms
  exact preservesLimits_of_reflects_of_preserves T U

lemma nativeExtension_preservesFiniteLimits : PreservesFiniteLimits (extend X f) := by
  letI := moduleExtension_preservesSmallLimits f b
  unfold extend Sheaf.composeAndSheafify
  infer_instance

lemma nativeExtension_preservesHomology : (extend X f).PreservesHomology := by
  letI := nativeExtension_preservesFiniteLimits X f b
  exact ((Functor.exact_tfae (extend X f)).out 3 2).mp
    (show PreservesFiniteLimits (extend X f) ∧ PreservesFiniteColimits (extend X f)
      from ⟨inferInstance, inferInstance⟩)

lemma nativeExtension_preservesMonomorphisms : (extend X f).PreservesMonomorphisms := by
  letI := nativeExtension_preservesFiniteLimits X f b
  infer_instance

lemma nativeRestriction_preservesInjectiveObjects :
    (restrict X f).PreservesInjectiveObjects := by
  letI := nativeExtension_preservesMonomorphisms X f b
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (adjunction X f)

end CodexAIGC.MixedHodge.NativeSheafCoefficients




