import CodexAIGCNativeFiniteFreeDerivedCanonicalSquare
import CodexAIGCNativeAcyclicSheafResolutionNaturality
import CodexAIGCNativeObjectDerivedMaps

/-! Actual: the actual injective-resolution desc map gives
an actual map of the extended acyclic resolutions and a proved augmented
square. None of the compatibility equations is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def extendedInjectiveResolutionMapNat {A B : NativeModuleSheaves.ModuleSheaf R X}
    (g : A ⟶ B) : extendedInjectiveResolutionNat X f A ⟶
      extendedInjectiveResolutionNat X f B :=
  ((extend X f).mapHomologicalComplex (.up ℕ)).map
    (InjectiveResolution.desc g (NativeModuleSheaves.nativeInjectiveResolution R X B)
      (NativeModuleSheaves.nativeInjectiveResolution R X A))

lemma extendedInjectiveResolutionMapNat_square
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) :
    extendedInjectiveResolutionAugmentationNat X f A ≫
        extendedInjectiveResolutionMapNat X f g =
      (CochainComplex.single₀ (NativeModuleSheaves.ModuleSheaf S X)).map
          ((extend X f).map g) ≫
        extendedInjectiveResolutionAugmentationNat X f B := by
  unfold extendedInjectiveResolutionAugmentationNat extendedInjectiveResolutionMapNat
  rw [Category.assoc, ← Functor.map_comp, InjectiveResolution.desc_commutes,
    Functor.map_comp, ← Category.assoc]
  have h := (HomologicalComplex.singleMapHomologicalComplex (extend X f)
    (.up ℕ) 0).inv.naturality g
  change (CochainComplex.single₀ (NativeModuleSheaves.ModuleSheaf S X)).map
      ((extend X f).map g) ≫
      ((HomologicalComplex.singleMapHomologicalComplex (extend X f) (.up ℕ) 0).app B).inv =
    ((HomologicalComplex.singleMapHomologicalComplex (extend X f) (.up ℕ) 0).app A).inv ≫
      ((extend X f).mapHomologicalComplex (.up ℕ)).map
        ((CochainComplex.single₀ (NativeModuleSheaves.ModuleSheaf R X)).map g) at h
  rw [← h, Category.assoc]

def extendedInjectiveResolutionMap {A B : NativeModuleSheaves.ModuleSheaf R X}
    (g : A ⟶ B) : extendedInjectiveResolutionBounded X f A ⟶
      extendedInjectiveResolutionBounded X f B :=
  ObjectProperty.homMk (extendMap (extendedInjectiveResolutionMapNat X f g)
    ComplexShape.embeddingUpNat)

lemma extendedInjectiveResolutionMap_square
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) :
    NativeModuleSheaves.nativeSheafObjectAsBoundedComplexMap S X ((extend X f).map g) ≫
        extendedInjectiveResolutionAugmentation X f B =
      extendedInjectiveResolutionAugmentation X f A ≫ extendedInjectiveResolutionMap X f g := by
  apply ObjectProperty.hom_ext
  change extendMap
      ((CochainComplex.single₀ (NativeModuleSheaves.ModuleSheaf S X)).map ((extend X f).map g))
      ComplexShape.embeddingUpNat ≫
      extendMap (extendedInjectiveResolutionAugmentationNat X f B) ComplexShape.embeddingUpNat =
    extendMap (extendedInjectiveResolutionAugmentationNat X f A) ComplexShape.embeddingUpNat ≫
      extendMap (extendedInjectiveResolutionMapNat X f g) ComplexShape.embeddingUpNat
  rw [← extendMap_comp, ← extendMap_comp]
  exact congrArg (fun t => extendMap t ComplexShape.embeddingUpNat)
    (extendedInjectiveResolutionMapNat_square X f g).symm

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))
include b

lemma extendedInjectiveResolutionComputedIso_naturality
    {A B : NativeModuleSheaves.ModuleSheaf R X} (g : A ⟶ B) (n : ℕ) :
    (NativeModuleSheaves.nativeDerivedGlobalSections S X n).map ((extend X f).map g) ≫
        (extendedInjectiveResolutionComputedIso X f b B n).hom =
      (extendedInjectiveResolutionComputedIso X f b A n).hom ≫
        HomologicalComplex.homologyMap
          (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).map
            (extendedInjectiveResolutionMap X f g).hom) (n : ℤ) := by
  letI := extendedInjectiveResolutionAugmentation_quasiIso X f b A
  letI := extendedInjectiveResolutionAugmentation_quasiIso X f b B
  exact NativeModuleSheaves.nativeAcyclicSheafResolutionComputedIso_naturality S X
    ((extend X f).map g) (extendedInjectiveResolutionMap X f g)
    (extendedInjectiveResolutionAugmentation X f A)
    (extendedInjectiveResolutionAugmentation X f B)
    (extendedInjectiveResolutionTerm_acyclic X f b A)
    (extendedInjectiveResolutionTerm_acyclic X f b B)
    (extendedInjectiveResolutionMap_square X f g) n

end CodexAIGC.MixedHodge.NativeSheafCoefficients

