import CodexAIGCNativeFlatSheafExtension
import CodexAIGCNativeRestrictionGlobalSections
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality
import CodexAIGCComplexCohomologyFunctor

/-! Prepared: true bounded-below hypercohomology commutes with coefficient
restriction for flat extension. No scalar-extension comparison is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictPlus (C : CochainComplex.Plus (ModuleSheaf S X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨(restrictComplex X f).obj C.obj, by
    obtain ⟨d, hd⟩ := C.property
    letI := hd
    refine ⟨d, ?_⟩
    change CochainComplex.IsStrictlyGE
      (((restrict X f).mapHomologicalComplex (.up ℤ)).obj C.obj) d
    infer_instance⟩

def flatRestrictHypercohomologyIso (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (restrictPlus X f C)) ≅
    (ModuleCat.restrictScalars f).obj ((nativeHypercohomologyFunctor S X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q.obj C)) := by
  let T := restrict X f
  let U := ModuleCat.restrictScalars f
  let I := nativePlusInjectiveComplex S X C
  let J := (T.mapHomologicalComplex (.up ℤ)).obj I
  letI : T.PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X f hf
  letI : CochainComplex.IsStrictlyGE J (nativePlusLowerBound S X C - 1) := inferInstance
  letI (j : ℤ) : Injective (J.X j) := by
    change Injective (T.obj (I.X j))
    infer_instance
  letI : CochainComplex.IsKInjective J := CochainComplex.isKInjective_of_injective J
    (nativePlusLowerBound S X C - 1)
  let u := (T.mapHomologicalComplex (.up ℤ)).map
    (nativeComplexInjectiveReplacementι S X C.obj (nativePlusLowerBound S X C))
  letI : QuasiIso u := by
    dsimp only [u]
    infer_instance
  let Hn := homologyFunctor (ModuleCat R) (.up ℤ) n
  let e := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app I
  letI : U.PreservesHomology :=
    ((Functor.exact_tfae U).out 3 2).mp
      (show PreservesFiniteLimits U ∧ PreservesFiniteColimits U from
        ⟨inferInstance, inferInstance⟩)
  exact nativeHypercohomologyAnyReplacementIso R X (restrictPlus X f C) J u n ≪≫
    Hn.mapIso e ≪≫
    mappedCohomologyIso U (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj I) n ≪≫
    U.mapIso (nativeHypercohomologyComputedIso S X C n).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients