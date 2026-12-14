import CodexAIGCPetersSteenbrinkCh04ConstantSheafMaps
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence

/-! The actual pullback on constant-sheaf cohomology. A coefficient
constant maps to the same constant on the source, then to its injective
resolution. The source and target global sections use the same resolution. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch02

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Ch04 NativeModuleSheaves NativeSheafCoefficients

private def pushforwardComplex (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y) :
    CochainComplex (ModuleSheaf R X) ℤ ⥤ CochainComplex (ModuleSheaf R Y) ℤ :=
  let F : ModuleSheaf R X ⥤ ModuleSheaf R Y := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
  F.mapHomologicalComplex (.up ℤ)

private abbrev constantResolution (R : Type) [CommRing R] (X : TopCat) :=
  nativePlusInjectiveComplex R X (constantPlus R X)

private def constantResolutionAugment (R : Type) [CommRing R] (X : TopCat) :
    constantComplex R X ⟶ constantResolution R X := by
  let C := constantPlus R X
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R X C) := Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι R X C.obj (nativePlusLowerBound R X C)

private def pushforwardResolution (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y) :
    CochainComplex.Plus (ModuleSheaf R Y) :=
  ⟨(pushforwardComplex R f).obj (constantResolution R X), by sorry⟩

private theorem pushforwardResolution_isKInjective (R : Type) [CommRing R]
    {X Y : TopCat} (f : X ⟶ Y) : (pushforwardResolution R f).obj.IsKInjective := by
  sorry

/-- The map of derived sheaf complexes defining pullback on constants. -/
def constantToPushforwardResolution (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y) :
    constantPlus R Y ⟶ pushforwardResolution R f :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle
    (Ch04.constantDirectImageUnit R f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R X)).inv ≫
        (constantResolutionAugment R X).f 0)) (by sorry))

private def pushforwardSectionsIso (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y)
    (S : ModuleSheaf R X) :
    (nativeGlobalSections R Y).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj S) ≅
      (nativeGlobalSections R X).obj S :=
  (globalSectionsWholeIso Y R).app _ ≪≫ (eqToIso (by
    change S.obj.obj (op ((Opens.map f).obj ⊤)) = S.obj.obj (op ⊤)
    congr 2)) ≪≫ (globalSectionsWholeIso X R).symm.app S

private def pushedResolutionSectionsIso (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y) :
    ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).obj (pushforwardResolution R f).obj ≅
      ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj (constantResolution R X) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => pushforwardSectionsIso R f ((constantResolution R X).X n)) (by sorry)

/-- Actual ordinary pullback from the map on the constants and the
identification of global sections of the pushed resolution. -/
def bettiPullback (R : Type) [CommRing R] {X Y : TopCat} (f : X ⟶ Y) (n : ℤ) :
    ordinaryCohomology R Y n ⟶ ordinaryCohomology R X n := by
  let J := pushforwardResolution R f
  letI := pushforwardResolution_isKInjective R f
  let e := nativeHypercohomologyAnyReplacementIso R Y J J.obj (𝟙 _) n ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) n).mapIso
      (pushedResolutionSectionsIso R f) ≪≫
    (nativeHypercohomologyComputedIso R X (constantPlus R X) n).symm
  let H := (CochainComplex.Plus.quasiIso (ModuleSheaf R Y)).Q ⋙ nativeHypercohomologyFunctor R Y n
  exact H.map (constantToPushforwardResolution R f) ≫ e.hom

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch02
