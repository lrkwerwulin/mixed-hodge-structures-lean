import CodexAIGCNativeGodementObjectComputation
import CodexAIGCNativeAcyclicSheafResolutionNaturality
import CodexAIGCNativeGodementAugmentationNaturality

/-! Prepared, unverified: Godement's actual augmented resolution square
makes its B.18 computation natural. No cohomology square is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementObjectBoundedMap {A B : ModuleSheaf R X} (f : A ⟶ B) :
    nativeGodementObjectBoundedComplex R X A ⟶ nativeGodementObjectBoundedComplex R X B :=
  ObjectProperty.homMk (extendMap ((NativeGodement.resolutionFunctor R X).map f)
    ComplexShape.embeddingUpNat)

lemma nativeGodementObjectBoundedAugmentation_square
    {A B : ModuleSheaf R X} (f : A ⟶ B) :
    nativeSheafObjectAsBoundedComplexMap R X f ≫
        nativeGodementObjectBoundedAugmentation R X B =
      nativeGodementObjectBoundedAugmentation R X A ≫
        nativeGodementObjectBoundedMap R X f := by
  apply ObjectProperty.hom_ext
  change extendMap ((CochainComplex.single₀ (ModuleSheaf R X)).map f)
      ComplexShape.embeddingUpNat ≫
      extendMap (NativeGodement.resolutionAugmentation R X B) ComplexShape.embeddingUpNat =
    extendMap (NativeGodement.resolutionAugmentation R X A) ComplexShape.embeddingUpNat ≫
      extendMap ((NativeGodement.resolutionFunctor R X).map f) ComplexShape.embeddingUpNat
  have h := congrArg ((ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X)).map)
    ((NativeGodement.resolutionAugmentationNat R X).naturality f)
  change extendMap (((CochainComplex.single₀ (ModuleSheaf R X)).map f) ≫
      NativeGodement.resolutionAugmentation R X B) ComplexShape.embeddingUpNat =
    extendMap (NativeGodement.resolutionAugmentation R X A ≫
      (NativeGodement.resolutionFunctor R X).map f) ComplexShape.embeddingUpNat at h
  simpa only [extendMap_comp] using h

lemma nativeGodementObjectComputedIso_naturality
    {A B : ModuleSheaf R X} (f : A ⟶ B) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).map f ≫
        (nativeGodementObjectComputedIso R X B n).hom =
      (nativeGodementObjectComputedIso R X A n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          (nativeGodementObjectBoundedMap R X f).hom) (n : ℤ) :=
  nativeAcyclicSheafResolutionComputedIso_naturality R X f
    (nativeGodementObjectBoundedMap R X f)
    (nativeGodementObjectBoundedAugmentation R X A)
    (nativeGodementObjectBoundedAugmentation R X B)
    (nativeGodementObjectTerm_acyclic R X A) (nativeGodementObjectTerm_acyclic R X B)
    (nativeGodementObjectBoundedAugmentation_square R X f) n

end CodexAIGC.MixedHodge.NativeModuleSheaves
