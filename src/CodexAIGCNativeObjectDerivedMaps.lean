import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeDerivedReplacementMapNaturality

/-! Prepared, unverified: actual maps between degree-zero sheaf complexes
and their extended injective resolutions, including the augmentation square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeSheafObjectAsBoundedComplexMap {S T : ModuleSheaf R X} (f : S ⟶ T) :
    nativeSheafObjectAsBoundedComplex R X S ⟶ nativeSheafObjectAsBoundedComplex R X T :=
  ObjectProperty.homMk (extendMap ((CochainComplex.single₀ (ModuleSheaf R X)).map f)
    ComplexShape.embeddingUpNat)

def nativeObjectResolutionExtendedMap {S T : ModuleSheaf R X} (f : S ⟶ T) :
    nativeInjectiveResolutionExtendedComplex R X S ⟶
      nativeInjectiveResolutionExtendedComplex R X T :=
  extendMap (InjectiveResolution.desc f (nativeInjectiveResolution R X T)
    (nativeInjectiveResolution R X S)) ComplexShape.embeddingUpNat

lemma nativeObjectResolutionExtendedMap_square {S T : ModuleSheaf R X} (f : S ⟶ T) :
    (nativeSheafObjectAsBoundedComplexMap R X f).hom ≫ nativeInjectiveResolutionExtendedι R X T =
      nativeInjectiveResolutionExtendedι R X S ≫ nativeObjectResolutionExtendedMap R X f := by
  change extendMap ((CochainComplex.single₀ (ModuleSheaf R X)).map f) _ ≫
    extendMap (nativeInjectiveResolution R X T).ι _ =
    extendMap (nativeInjectiveResolution R X S).ι _ ≫
      extendMap (InjectiveResolution.desc f (nativeInjectiveResolution R X T)
        (nativeInjectiveResolution R X S)) _
  rw [← extendMap_comp, ← extendMap_comp, InjectiveResolution.desc_commutes]

end CodexAIGC.MixedHodge.NativeModuleSheaves
