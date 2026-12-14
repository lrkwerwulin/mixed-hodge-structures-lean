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

theorem derivedDirectImage_bounded (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    ∃ n : ℤ, (derivedDirectImageComplex R f C).IsStrictlyGE n := by
  refine ⟨nativePlusLowerBound R S C - 1,
    (CochainComplex.isStrictlyGE_iff _ _).2 ?_⟩
  intro i hi
  exact (TopCat.Sheaf.pushforward (ModuleCat R) f).map_isZero
    ((nativePlusInjectiveComplex R S C).isZero_of_isStrictlyGE
      (nativePlusLowerBound R S C - 1) i hi)

def derivedDirectImagePlus (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    CochainComplex.Plus (ModuleSheaf R T) :=
  ⟨derivedDirectImageComplex R f C, derivedDirectImage_bounded R f C⟩

theorem derivedDirectImage_isKInjective (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) :
    (derivedDirectImageComplex R f C).IsKInjective := by
  let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
  letI : RepresentablyFlat (Opens.map f) := by
    refine ⟨fun O => ?_⟩
    refine { nonempty := ⟨StructuredArrow.mk (homOfLE (show O ≤ (Opens.map f).obj ⊤ from le_top))⟩
             cone_objs := ?_, cone_maps := ?_ }
    · intro U V
      let A : StructuredArrow O (Opens.map f) :=
        StructuredArrow.mk (homOfLE (show O ≤ (Opens.map f).obj (U.right ⊓ V.right) from
          fun x hx => ⟨leOfHom U.hom hx, leOfHom V.hom hx⟩))
      exact ⟨A, StructuredArrow.homMk (homOfLE inf_le_left),
        StructuredArrow.homMk (homOfLE inf_le_right), trivial⟩
    · intro U V a b
      exact ⟨U, 𝟙 U, by ext; exact Subsingleton.elim _ _⟩
  letI : PreservesFiniteLimits (TopCat.Sheaf.pullback (ModuleCat.{0} R) f) := by
    dsimp [TopCat.Sheaf.pullback]
    apply Functor.sheafPullbackConstruction.preservesFiniteLimits
  letI : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f)
  obtain ⟨n, hn⟩ := derivedDirectImage_bounded R f C
  letI := hn
  letI (i : ℤ) : Injective ((derivedDirectImageComplex R f C).X i) := by
    change Injective (F.obj ((nativePlusInjectiveComplex R S C).X i))
    infer_instance
  exact CochainComplex.isKInjective_of_injective (derivedDirectImageComplex R f C) n

/-- The Grothendieck comparison RΓ_T Rf_* = RΓ_S is computed using the
actual pushed K-injective model and the canonical whole-section identity. -/
def derivedDirectImageHyperIso (R : Type) [CommRing R] {S T : TopCat}
    (f : S ⟶ T) (C : CochainComplex.Plus (ModuleSheaf R S)) (k : ℤ) :
    hypercohomology R T (derivedDirectImagePlus R f C) k ≅ hypercohomology R S C k := by
  letI := derivedDirectImage_isKInjective R f C
  exact nativeHypercohomologyAnyReplacementIso R T (derivedDirectImagePlus R f C)
      (derivedDirectImageComplex R f C) (𝟙 _) k ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) k).mapIso
      (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S C)) ≪≫
    (nativeHypercohomologyComputedIso R S C k).symm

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
