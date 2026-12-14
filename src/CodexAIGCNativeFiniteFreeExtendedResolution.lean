import CodexAIGCNativeFiniteFreeExtensionAcyclicity
import CodexAIGCNativeAcyclicSheafResolutionComputation

/-! Actual: extension of the actual injective resolution is
an actual bounded-below augmented Gamma-acyclic resolution. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))

def extendedInjectiveResolutionNat (A : NativeModuleSheaves.ModuleSheaf R X) :
    CochainComplex (NativeModuleSheaves.ModuleSheaf S X) ℕ :=
  ((extend X f).mapHomologicalComplex (.up ℕ)).obj
    (NativeModuleSheaves.nativeInjectiveResolution R X A).cocomplex

def extendedInjectiveResolutionAugmentationNat (A : NativeModuleSheaves.ModuleSheaf R X) :
    (CochainComplex.single₀ (NativeModuleSheaves.ModuleSheaf S X)).obj
      ((extend X f).obj A) ⟶ extendedInjectiveResolutionNat X f A :=
  ((HomologicalComplex.singleMapHomologicalComplex (extend X f) (.up ℕ) 0).app A).inv ≫
    ((extend X f).mapHomologicalComplex (.up ℕ)).map
      (NativeModuleSheaves.nativeInjectiveResolution R X A).ι

include b
lemma extendedInjectiveResolutionAugmentationNat_quasiIso
    (A : NativeModuleSheaves.ModuleSheaf R X) :
    QuasiIso (extendedInjectiveResolutionAugmentationNat X f A) := by
  letI := nativeExtension_preservesHomology X f b
  unfold extendedInjectiveResolutionAugmentationNat
  infer_instance

omit b in
def extendedInjectiveResolutionBounded (A : NativeModuleSheaves.ModuleSheaf R X) :
    CochainComplex.Plus (NativeModuleSheaves.ModuleSheaf S X) :=
  ⟨(extendedInjectiveResolutionNat X f A).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

omit b in
def extendedInjectiveResolutionAugmentation (A : NativeModuleSheaves.ModuleSheaf R X) :
    NativeModuleSheaves.nativeSheafObjectAsBoundedComplex S X ((extend X f).obj A) ⟶
      extendedInjectiveResolutionBounded X f A :=
  ObjectProperty.homMk (extendMap (extendedInjectiveResolutionAugmentationNat X f A)
    ComplexShape.embeddingUpNat)

lemma extendedInjectiveResolutionAugmentation_quasiIso
    (A : NativeModuleSheaves.ModuleSheaf R X) :
    QuasiIso (extendedInjectiveResolutionAugmentation X f A).hom := by
  letI := extendedInjectiveResolutionAugmentationNat_quasiIso X f b A
  change QuasiIso (extendMap (extendedInjectiveResolutionAugmentationNat X f A)
    ComplexShape.embeddingUpNat)
  infer_instance

lemma extendedInjectiveResolutionTerm_acyclic
    (A : NativeModuleSheaves.ModuleSheaf R X) (i : ℤ) :
    NativeModuleSheaves.NativeGlobalSectionsAcyclic S X
      ((extendedInjectiveResolutionBounded X f A).obj.X i) := by
  let E := extendedInjectiveResolutionNat X f A
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply NativeModuleSheaves.nativeGlobalSectionsAcyclic_of_iso S X
      (E.extendXIso ComplexShape.embeddingUpNat he).symm
    intro n
    let I := NativeModuleSheaves.nativeInjectiveResolution R X A
    letI := I.injective (Int.toNat i)
    exact extendedInjective_higherGamma_isZero X f b (I.cocomplex.X (Int.toNat i)) n
  · apply NativeModuleSheaves.nativeGlobalSectionsAcyclic_of_isZero
    exact E.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

def extendedInjectiveResolutionComputedIso (A : NativeModuleSheaves.ModuleSheaf R X)
    (n : ℕ) :
    (NativeModuleSheaves.nativeDerivedGlobalSections S X n).obj ((extend X f).obj A) ≅
      (((NativeModuleSheaves.nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
        (extendedInjectiveResolutionBounded X f A).obj).homology (n : ℤ) := by
  letI := extendedInjectiveResolutionAugmentation_quasiIso X f b A
  exact NativeModuleSheaves.nativeAcyclicSheafResolutionComputedIso S X _ _
    (extendedInjectiveResolutionAugmentation X f A)
    (extendedInjectiveResolutionTerm_acyclic X f b A) n

end CodexAIGC.MixedHodge.NativeSheafCoefficients

