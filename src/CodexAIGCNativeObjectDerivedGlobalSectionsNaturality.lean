import CodexAIGCNativeObjectDerivedMaps
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality
import CodexAIGCNativeComplexFunctorExtendNaturality

/-! Prepared, unverified: the actual object/complex RΓ dictionary is
natural. Every constituent arrow square is derived from actual resolution
maps and zero-extension naturality; object isomorphisms alone are not used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeObjectComplexDerivedGlobalSectionsIso_naturality
    {S T : ModuleSheaf R X} (f : S ⟶ T) (n : ℕ) :
    (nativeHypercohomologyFunctor R X (n : ℤ)).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map
        (nativeSheafObjectAsBoundedComplexMap R X f)) ≫
      (nativeObjectComplexDerivedGlobalSectionsIso R X T n).hom =
    (nativeObjectComplexDerivedGlobalSectionsIso R X S n).hom ≫
      (nativeDerivedGlobalSections R X n).map f := by
  let I := nativeInjectiveResolution R X S
  let J := nativeInjectiveResolution R X T
  let d := InjectiveResolution.desc f J I
  let Γ := nativeGlobalSections R X
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (.up ℤ) (n : ℤ)
  let B (A : ModuleSheaf R X) := H.mapIso
    (nativeFunctorMapComplexExtendIso Γ (nativeInjectiveResolution R X A).cocomplex
      ComplexShape.embeddingUpNat)
  let E (A : ModuleSheaf R X) := (nativeGlobalResolutionComplex R X A).extendHomologyIso
    ComplexShape.embeddingUpNat (show (n : ℤ) = (n : ℤ) from rfl)
  let D (A : ModuleSheaf R X) := (nativeDerivedGlobalSectionsComputedIso R X A n).symm
  let A (Y : ModuleSheaf R X) := nativeHypercohomologyAnyReplacementIso R X
    (nativeSheafObjectAsBoundedComplex R X Y)
    (nativeInjectiveResolutionExtendedComplex R X Y)
    (nativeInjectiveResolutionExtendedι R X Y) (n : ℤ)
  have h₁ := nativeHypercohomologyAnyReplacementIso_naturality R X
    (nativeSheafObjectAsBoundedComplexMap R X f)
    (nativeInjectiveResolutionExtendedComplex R X S)
    (nativeInjectiveResolutionExtendedComplex R X T)
    (nativeInjectiveResolutionExtendedι R X S) (nativeInjectiveResolutionExtendedι R X T)
    (nativeObjectResolutionExtendedMap R X f)
    (nativeObjectResolutionExtendedMap_square R X f) (n : ℤ)
  have h₂ := congrArg H.map
    (nativeFunctorMapComplexExtendIso_naturality Γ ComplexShape.embeddingUpNat d)
  have h₃ := HomologicalComplex.extendHomologyIso_hom_naturality
    ((Γ.mapHomologicalComplex (.up ℕ)).map d) ComplexShape.embeddingUpNat
    (show (n : ℤ) = (n : ℤ) from rfl)
  have h₄ := (InjectiveResolution.isoRightDerivedObj_inv_naturality f I J d
    (InjectiveResolution.desc_commutes_zero f J I) Γ n).symm
  simp only [Functor.map_comp] at h₂
  simp only [Functor.comp_map] at h₄
  have q₁ := congrArg (fun t => t ≫ (B T).hom ≫ (E T).hom ≫ (D T).hom) h₁
  have q₂ := congrArg (fun t => (A S).hom ≫ t ≫ (E T).hom ≫ (D T).hom) h₂
  have q₃ := congrArg (fun t => (A S).hom ≫ (B S).hom ≫ t ≫ (D T).hom) h₃
  have q₄ := congrArg (fun t => (A S).hom ≫ (B S).hom ≫ (E S).hom ≫ t) h₄
  simp only [Category.assoc] at q₁ q₂ q₃ q₄
  convert ((q₁.trans q₂).trans q₃).trans q₄ using 1
  all_goals try simp only [nativeObjectComplexDerivedGlobalSectionsIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves
