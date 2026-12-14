import CodexAIGCNativeFiniteFreeResolutionNaturality
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Actual: genuine Nat-to-Z sections-homology transport
naturality for the actual extended injective-resolution desc map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma extendedResolutionSectionsNatHomologyIso_naturality
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).map
          (extendedInjectiveResolutionMap X f g).hom) (n : ℤ) ≫
        (extendedResolutionSectionsNatHomologyIso X f B n).hom =
      (extendedResolutionSectionsNatHomologyIso X f A n).hom ≫
        HomologicalComplex.homologyMap
          (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℕ)).map
            (extendedInjectiveResolutionMapNat X f g)) n := by
  let Γ := NativeModuleSheaves.nativeGlobalSections S X
  let H := HomologicalComplex.homologyFunctor (ModuleCat S) (.up ℤ) (n : ℤ)
  let d := extendedInjectiveResolutionMapNat X f g
  have h₁ := congrArg H.map
    (NativeModuleSheaves.nativeFunctorMapComplexExtendIso_naturality Γ
      ComplexShape.embeddingUpNat d)
  have h₂ := HomologicalComplex.extendHomologyIso_hom_naturality
    ((Γ.mapHomologicalComplex (.up ℕ)).map d) ComplexShape.embeddingUpNat
    (show (n : ℤ) = (n : ℤ) from rfl)
  simp only [Functor.map_comp] at h₁
  have q₁ := congrArg (fun t => t ≫
    (((Γ.mapHomologicalComplex (.up ℕ)).obj
      (extendedInjectiveResolutionNat X f B)).extendHomologyIso
      ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)).hom) h₁
  have q₂ := congrArg (fun t =>
    (H.mapIso (NativeModuleSheaves.nativeFunctorMapComplexExtendIso Γ
      (extendedInjectiveResolutionNat X f A) ComplexShape.embeddingUpNat)).hom ≫ t) h₂
  simp only [Category.assoc] at q₁ q₂
  convert q₁.trans q₂ using 1
  all_goals try simp only [extendedResolutionSectionsNatHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients


