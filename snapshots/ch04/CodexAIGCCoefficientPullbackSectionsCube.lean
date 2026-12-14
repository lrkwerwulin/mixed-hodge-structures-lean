import CodexAIGCCoefficientPullbackCube
import CodexAIGCCoefficientGlobalPushforward
import CodexAIGCCoefficientComputationNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.CoefficientPullbackSectionsCube
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

def pull (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) :
    (((nativeGlobalSections K U).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex K U (constantPlus K U))) ⟶
    (((nativeGlobalSections K V).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex K V (constantPlus K V))) :=
  ((nativeGlobalSections K U).mapHomologicalComplex (.up ℤ)).map
      (ContinuousInjectiveLift.lift K g).hom ≫
    (globalPushforwardComplexIso K g (nativePlusInjectiveComplex K V (constantPlus K V))).hom

def changeMap (Z : TopCat.{0}) :
    (((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex R Z (constantPlus R Z))) ⟶
    (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
      (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj
        (nativePlusInjectiveComplex S Z (constantPlus S Z)))) :=
  ((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.coefficient σ hσ Z).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Z
      (nativePlusInjectiveComplex S Z (constantPlus S Z))).hom

theorem left_factor : pull R f ≫ changeMap σ hσ Y =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.left σ hσ f) ≫
    (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Y
      (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom := by
  have hn := DirectImageComposition.globalIso_naturality R f
    (CoefficientPullbackCube.coefficient σ hσ Y).hom
  change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (directImageComplexMap R f (CoefficientPullbackCube.coefficient σ hσ Y).hom) ≫
      (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
        (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom =
    (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R Y (constantPlus R Y))).hom ≫
      ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map
        (CoefficientPullbackCube.coefficient σ hσ Y).hom at hn
  simp only [pull,changeMap,CoefficientPullbackCube.left,CategoryTheory.Functor.map_comp,Category.assoc]
  rw [reassoc_of% hn]

theorem right_factor : changeMap σ hσ X ≫
    ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (pull S f) =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.right σ hσ f) ≫
    (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Y
      (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom := by
  have hn := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X σ) (.up ℤ)).hom.naturality
    (ContinuousInjectiveLift.lift S f).hom
  change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      ((restrictComplex X σ).map (ContinuousInjectiveLift.lift S f).hom) ≫
      (CoefficientDirectImage.globalSectionsIso σ X
        (directImageComplex S f (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom =
    (CoefficientDirectImage.globalSectionsIso σ X
      (nativePlusInjectiveComplex S X (constantPlus S X))).hom ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).map
          (ContinuousInjectiveLift.lift S f).hom) at hn
  simp only [pull,changeMap,CoefficientPullbackCube.right,CategoryTheory.Functor.map_comp,Category.assoc]
  rw [CoefficientGlobalPushforward.complex σ f
    (nativePlusInjectiveComplex S Y (constantPlus S Y))]
  rw [reassoc_of% hn]

theorem homology_square (n : ℤ) :
    homologyMap (pull R f) n ≫ homologyMap (changeMap σ hσ Y) n =
    homologyMap (changeMap σ hσ X) n ≫
      homologyMap (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (pull S f)) n := by
  letI : (nativeGlobalSections R X).Additive := Functor.additive_of_preserves_binary_products _
  have hh := ((nativeGlobalSections R X).mapHomotopy
    (CoefficientPullbackCube.homotopy σ hσ f).some).homologyMap_eq n
  rw [← homologyMap_comp,← homologyMap_comp,left_factor,right_factor]
  simp only [homologyMap_comp]
  rw [hh]

theorem mapped_homology_square (n : ℤ) :
    homologyMap (pull R f) n ≫ homologyMap (changeMap σ hσ Y) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S Y).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S Y (constantPlus S Y))) n).hom =
    homologyMap (changeMap σ hσ X) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S X (constantPlus S X))) n).hom ≫
      (ModuleCat.restrictScalars σ).map (homologyMap (pull S f) n) := by
  rw [← Category.assoc,homology_square,Category.assoc]
  rw [mappedCohomologyIso_naturality]

end CodexAIGC.CoefficientPullbackSectionsCube
