import CodexAIGCNativeFlatHypercohomologyRestriction

/-! Prepared, unverified: the full actual homotopy-valued RΓ restriction
comparison, assembled from true K-injective replacements and Γ restriction.
This upgrades the genuine degreewise computation without scalar-extension
invertibility assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def flatRestrictComplexDerivedGlobalSectionsIso (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf S X)) :
    (nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj (restrictPlus X f C)) ≅
    ((ModuleCat.restrictScalars f).mapHomotopyCategory (.up ℤ)).obj
      ((nativeComplexDerivedGlobalSections S X).obj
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
  letI : QuasiIso u := by dsimp only [u]; infer_instance
  let GSI := ((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj I
  let e := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)).app I
  exact nativeComplexDerivedGlobalSectionsAnyReplacementIso R X (restrictPlus X f C) J u ≪≫
    (HomotopyCategory.quotient (ModuleCat R) (.up ℤ)).mapIso e ≪≫
    ((U.mapHomotopyCategoryFactors (.up ℤ)).app GSI).symm ≪≫
    (U.mapHomotopyCategory (.up ℤ)).mapIso
      (nativeComplexDerivedGlobalSectionsComputedIso S X C).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients