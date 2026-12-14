import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology
import CodexAIGCNativeStrictReplacementNormalization
import CodexAIGCStrictInjectiveLift
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientInjectiveLift
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat.{0}) (σ : R →+* S) (hσ : σ.Flat)

def restrictedChosen (D : CochainComplex.Plus (ModuleSheaf S X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  restrictPlus X σ (NativeStrictReplacementComparison.chosenPlus S X D)

include hσ in
theorem restricted_degree (D : CochainComplex.Plus (ModuleSheaf S X)) (i : ℤ) :
    Injective ((restrictedChosen X σ D).obj.X i) := by
  letI : (restrict X σ).PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X σ hσ
  letI : D.obj.IsStrictlyGE (nativePlusLowerBound S X D) := nativePlusLowerBound_isStrictlyGE S X D
  letI : Injective ((nativePlusInjectiveComplex S X D).X i) :=
    nativeComplexInjectiveReplacement_degree_injective S X D.obj (nativePlusLowerBound S X D) i
  change Injective ((restrict X σ).obj ((nativePlusInjectiveComplex S X D).X i))
  infer_instance

include hσ in
theorem restricted_kInjective (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (restrictedChosen X σ D).obj.IsKInjective := by
  obtain ⟨n,hn⟩ := (restrictedChosen X σ D).property
  letI := hn
  letI (i : ℤ) : Injective ((restrictedChosen X σ D).obj.X i) := restricted_degree X σ hσ D i
  exact CochainComplex.isKInjective_of_injective (restrictedChosen X σ D).obj n

def restrictedAugmentation (D : CochainComplex.Plus (ModuleSheaf S X)) :
    restrictPlus X σ D ⟶ restrictedChosen X σ D :=
  restrictPlusMap X σ (NativeStrictReplacementComparison.augmentation S X D)

instance restrictedAugmentation_quasiIso (D : CochainComplex.Plus (ModuleSheaf S X)) :
    QuasiIso (restrictedAugmentation X σ D).hom := by
  change QuasiIso (((restrict X σ).mapHomologicalComplex (.up ℤ)).map
    (NativeStrictReplacementComparison.augmentation S X D).hom)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

include hσ in
theorem exists_lift (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :
    ∃ g : NativeStrictReplacementComparison.chosenPlus R X C ⟶ restrictedChosen X σ D,
      NativeStrictReplacementComparison.augmentation R X C ≫ g = p ≫ restrictedAugmentation X σ D := by
  letI (i : ℤ) : Injective ((restrictedChosen X σ D).obj.X i) := restricted_degree X σ hσ D i
  exact StrictInjectiveLift.exists_lift (NativeStrictReplacementComparison.augmentation R X C)
    (p ≫ restrictedAugmentation X σ D)

def lift (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :=
  Classical.choose (exists_lift X σ hσ C D p)

theorem square (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :
    NativeStrictReplacementComparison.augmentation R X C ≫ lift X σ hσ C D p =
      p ≫ restrictedAugmentation X σ D := Classical.choose_spec (exists_lift X σ hσ C D p)

end CodexAIGC.CoefficientInjectiveLift
