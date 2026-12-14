import CodexAIGCNativeRestrictionGlobalSections
import CodexAIGCNativeFiniteFreeRestrictionInjectives
import CodexAIGCExactInjectiveResolutionTransport
import CodexAIGCComplexCohomologyFunctor

/-! Actual: a finite-free extension makes coefficient
restriction preserve genuine injective resolutions. The actual restricted
R^n Gamma comparison is assembled from those resolutions and the canonical
Gamma restriction square, rather than supplied as input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

def restrictDerivedGlobalSectionsComputedIso
    (A : NativeModuleSheaves.ModuleSheaf S X) (n : ℕ) :
    (NativeModuleSheaves.nativeDerivedGlobalSections R X n).obj ((restrict X f).obj A) ≅
      (ModuleCat.restrictScalars f).obj
        ((NativeModuleSheaves.nativeDerivedGlobalSections S X n).obj A) := by
  let T := restrict X f
  let U := ModuleCat.restrictScalars f
  let GR := NativeModuleSheaves.nativeGlobalSections R X
  let GS := NativeModuleSheaves.nativeGlobalSections S X
  letI : T.PreservesInjectiveObjects := nativeRestriction_preservesInjectiveObjects X f b
  let I := injectiveResolution A
  let J := AcyclicResolution.mappedInjectiveResolution T I
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℕ) n
  let e := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℕ)).app
    I.cocomplex
  letI : U.PreservesHomology :=
    ((Functor.exact_tfae U).out 3 2).mp
      (show PreservesFiniteLimits U ∧ PreservesFiniteColimits U from
        ⟨inferInstance, inferInstance⟩)
  exact J.isoRightDerivedObj GR n ≪≫ Hn.mapIso e ≪≫
    mappedCohomologyIso U ((GS.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) n ≪≫
      U.mapIso (I.isoRightDerivedObj GS n).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients


