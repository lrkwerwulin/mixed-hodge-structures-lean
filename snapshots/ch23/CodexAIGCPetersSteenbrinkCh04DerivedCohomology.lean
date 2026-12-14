import CodexAIGCPetersSteenbrinkCh04DerivedDirectImageGlobal
import CodexAIGCPetersSteenbrinkCh04CohomologyComparison
import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.CategoryTheory.Sites.Pullback

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves

theorem directImage_bounded (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    ∃ n : ℤ, (directImageComplex R f C.obj).IsStrictlyGE n := by
  obtain ⟨n, hn⟩ := C.property
  letI := hn
  refine ⟨n, (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_isZero
    (C.obj.isZero_of_isStrictlyGE n i hi)

def directImagePlus (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨directImageComplex R f C.obj, directImage_bounded R f C⟩

def directImageToDerivedPlus (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    directImagePlus R f C ⟶ derivedDirectImagePlus R f C := ⟨directImageToDerived R f C⟩

def directImageHyperIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S))
    (h : QuasiIso (directImageToDerived R f C)) (k : ℤ) :
    hypercohomology R T (directImagePlus R f C) k ≅ hypercohomology R S C k := by
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf R T)
  let a := directImageToDerivedPlus R f C
  letI : IsIso (W.Q.map a) := Localization.inverts W.Q W a h
  exact (nativeHypercohomologyFunctor R T k).mapIso (asIso (W.Q.map a)) ≪≫
    derivedDirectImageHyperIso R f C k

theorem shiftPlus_bounded (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (w : ℤ) :
    ∃ n : ℤ, ((CochainComplex.shiftFunctor (ModuleSheaf R T) w).obj C.obj).IsStrictlyGE n := by
  obtain ⟨n, hn⟩ := C.property
  letI := hn
  exact ⟨n-w, C.obj.isStrictlyGE_shift n w (n-w) (by omega)⟩

def shiftPlus (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (w : ℤ) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨(CochainComplex.shiftFunctor (ModuleSheaf R T) w).obj C.obj, shiftPlus_bounded R T C w⟩

def injectiveAugmentation (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) :
    C.obj ⟶ nativePlusInjectiveComplex R T C := by
  letI : C.obj.IsStrictlyGE (nativePlusLowerBound R T C) := Classical.choose_spec C.property
  exact nativeComplexInjectiveReplacementι R T C.obj (nativePlusLowerBound R T C)

def globalSectionsShiftIso (R : Type) [CommRing R] (T : TopCat)
    (J : CochainComplex (ModuleSheaf R T) ℤ) (w : ℤ) :
    (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.shiftFunctor (ModuleSheaf R T) w).obj J)) ≅
    ((CochainComplex.shiftFunctor (ModuleCat R) w).obj
      (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj J)) :=
  (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).commShiftIso w).app J

/-- The shift comparison has the actual cohomological degree k+w. -/
def hypercohomologyShiftIso (R : Type) [CommRing R] (T : TopCat)
    (C : CochainComplex.Plus (ModuleSheaf R T)) (w k : ℤ) :
    hypercohomology R T (shiftPlus R T C w) k ≅ hypercohomology R T C (k+w) := by
  let J := (CochainComplex.shiftFunctor (ModuleSheaf R T) w).obj
    (nativePlusInjectiveComplex R T C)
  let a := (CochainComplex.shiftFunctor (ModuleSheaf R T) w).map (injectiveAugmentation R T C)
  letI : J.IsKInjective := by
    change CochainComplex.IsKInjective ((nativePlusInjectiveComplex R T C)⟦w⟧)
    infer_instance
  letI : QuasiIso a := by
    letI : QuasiIso (injectiveAugmentation R T C) := by
      dsimp [injectiveAugmentation]
      infer_instance
    change QuasiIso ((CategoryTheory.shiftFunctor (CochainComplex (ModuleSheaf R T) ℤ) w).map
      (injectiveAugmentation R T C))
    infer_instance
  exact nativeHypercohomologyAnyReplacementIso R T (shiftPlus R T C w) J a k ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
      (globalSectionsShiftIso R T (nativePlusInjectiveComplex R T C) w) ≪≫
    ((CochainComplex.ShiftSequence.shiftIso (ModuleCat R) w k (k+w) (by omega)).app
      (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj
        (nativePlusInjectiveComplex R T C))) ≪≫
    (nativeHypercohomologyComputedIso R T C (k+w)).symm

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
