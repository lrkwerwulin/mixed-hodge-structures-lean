import CodexAIGCPetersSteenbrinkCh04LogarithmicModels
import CodexAIGCNativeGlobalSectionsScalarComparison
import CodexAIGCNativeDerivedGlobalSectionsReplacementIndependence
import Mathlib.CategoryTheory.Sites.Pullback

/-! Global sections of a derived direct image, as used in Chapters IV and V. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

def globalPushforwardIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (A : ModuleSheaf R S) :
    (nativeGlobalSections R T).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≅
      (nativeGlobalSections R S).obj A :=
  (globalSectionsWholeIso T R).app ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj A) ≪≫
  (eqToIso (by
    change A.obj.obj (op ((Opens.map f).obj ⊤)) = A.obj.obj (op ⊤)
    congr 2)) ≪≫
  ((globalSectionsWholeIso S R).app A).symm

def globalPushforwardComplexIso (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)
    (C : CochainComplex (ModuleSheaf R S) ℤ) :
    (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj
      (directImageComplex R f C)) ≅
    (((nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)).obj C) :=
  Hom.isoOfComponents (fun n => globalPushforwardIso R f (C.X n)) (by
    intro i j hij
    have hj : i+1 = j := hij
    subst j
    have hT := (globalSectionsWholeIso T R).hom.naturality
      ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1)))
    have hS := (globalSectionsWholeIso S R).inv.naturality (C.d i (i+1))
    symm
    simp only [Functor.mapHomologicalComplex_obj_d, directImageComplex, CochainComplex.of_d]
    change (nativeGlobalSections R T).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1))) ≫
        ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) =
      ((globalSectionsWholeIso T R).hom.app _ ≫ (globalSectionsWholeIso S R).inv.app _) ≫
        (nativeGlobalSections R S).map (C.d i (i+1))
    rw [← Category.assoc, hT, Category.assoc]
    have hS' : (wholeSections T R).map
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).map (C.d i (i+1))) ≫
        (globalSectionsWholeIso S R).inv.app (C.X (i+1)) =
      (globalSectionsWholeIso S R).inv.app (C.X i) ≫
        (nativeGlobalSections R S).map (C.d i (i+1)) := hS
    exact (congrArg (fun u :
      (wholeSections T R).obj ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)) ⟶
        (nativeGlobalSections R S).obj (C.X (i+1)) =>
      (globalSectionsWholeIso T R).hom.app
        ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)) ≫ u) hS').trans
      (Category.assoc
        ((globalSectionsWholeIso T R).hom.app
          ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj (C.X i)))
        ((globalSectionsWholeIso S R).inv.app (C.X i))
        ((nativeGlobalSections R S).map (C.d i (i+1)))).symm)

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

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
