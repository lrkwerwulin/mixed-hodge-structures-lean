import CodexAIGCVoisinCh04DerivedFunctorMaps
import CodexAIGCNativeModuleDerivedGlobalSections

/-! Reuse Voisin I §4.2 on the exact module-sheaf category used here.
Both developments have the same pinned Lean/mathlib versions. The
comparison uses the same chosen injective resolution and its augmentation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

theorem nativeDerivedGlobalSectionsComputedIso_eq_voisin (A : ModuleSheaf R X) (n : ℕ) :
    nativeDerivedGlobalSectionsComputedIso R X A n =
      CodexAIGC.Voisin.Ch04.derivedComputedUsing (nativeGlobalSections R X)
        (nativeInjectiveResolution R X A) n := rfl

/-- Voisin 4.30 applies directly to the original module-sheaf
coefficients. The resolution choices and the underlying map are fixed. -/
theorem nativeDerivedGlobalSections_map_via_voisin {A B : ModuleSheaf R X}
    (f : A ⟶ B) (I : InjectiveResolution A) (J : InjectiveResolution B) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).map f =
      (CodexAIGC.Voisin.Ch04.derivedComputedUsing (nativeGlobalSections R X) I n).hom ≫
        ((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ) ⋙
          HomologicalComplex.homologyFunctor _ _ n).map (InjectiveResolution.desc f J I) ≫
        (CodexAIGC.Voisin.Ch04.derivedComputedUsing (nativeGlobalSections R X) J n).inv :=
  CodexAIGC.Voisin.Ch04.proposition_4_30 (nativeGlobalSections R X) f I J n

/-- Any two lifts of the same sheaf morphism give the same derived
cohomology map. This is the concrete resolution-independence interface. -/
theorem nativeDerivedGlobalSections_lift_independent {A B : ModuleSheaf R X}
    (f : A ⟶ B) (I : InjectiveResolution A) (J : InjectiveResolution B) (n : ℕ)
    (g h : I.cocomplex ⟶ J.cocomplex)
    (hg : I.ι ≫ g = (CochainComplex.single₀ _).map f ≫ J.ι)
    (hh : I.ι ≫ h = (CochainComplex.single₀ _).map f ≫ J.ι) :
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ) ⋙
      HomologicalComplex.homologyFunctor _ _ n).map g =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℕ) ⋙
      HomologicalComplex.homologyFunctor _ _ n).map h :=
  CodexAIGC.Voisin.Ch04.derived_map_independent_of_lift (nativeGlobalSections R X) f I J n g h hg hh

end CodexAIGC.MixedHodge.NativeModuleSheaves
