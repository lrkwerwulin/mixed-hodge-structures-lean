import CodexAIGCNativeAcyclicSheafResolutionComputation
import CodexAIGCNativeCycleGlobalSectionsAcyclic
import CodexAIGCNativeGodementTermAcyclicity
import CodexAIGCNativeGodementResolutionExactness

/-! Prepared, unverified: actual Godement resolution computes object R^nΓ.
Its term acyclicity comes from the genuine product-skyscraper construction;
the resolved sheaf itself is not assumed acyclic. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementObjectBoundedComplex (A : ModuleSheaf R X) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  ⟨((NativeGodement.resolutionFunctor R X).obj A).extend ComplexShape.embeddingUpNat,
    ⟨0, inferInstance⟩⟩

def nativeGodementObjectBoundedAugmentation (A : ModuleSheaf R X) :
    nativeSheafObjectAsBoundedComplex R X A ⟶ nativeGodementObjectBoundedComplex R X A :=
  ObjectProperty.homMk (extendMap (NativeGodement.resolutionAugmentation R X A)
    ComplexShape.embeddingUpNat)

instance nativeGodementObjectBoundedAugmentation_quasiIso (A : ModuleSheaf R X) :
    QuasiIso (nativeGodementObjectBoundedAugmentation R X A).hom := by
  change QuasiIso (extendMap (NativeGodement.resolutionAugmentation R X A)
    ComplexShape.embeddingUpNat)
  letI : QuasiIso (NativeGodement.resolutionAugmentation R X A) :=
    NativeGodement.resolutionAugmentation_quasiIso R X A
  infer_instance

lemma nativeGodementObjectTerm_acyclic (A : ModuleSheaf R X) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X ((nativeGodementObjectBoundedComplex R X A).obj.X i) := by
  let E := (NativeGodement.resolutionFunctor R X).obj A
  by_cases hi : 0 ≤ i
  · have he : ComplexShape.embeddingUpNat.f (Int.toNat i) = i := by
      simpa using Int.toNat_of_nonneg hi
    apply nativeGlobalSectionsAcyclic_of_iso R X (E.extendXIso ComplexShape.embeddingUpNat he).symm
    intro n
    exact NativeGodement.higherGlobalSections_resolutionTerm_zero R X A (Int.toNat i) n
  · apply nativeGlobalSectionsAcyclic_of_isZero
    exact E.isZero_extend_X ComplexShape.embeddingUpNat i (by
      intro j hj
      change (j : ℤ) = i at hj
      omega)

def nativeGodementObjectComputedIso (A : ModuleSheaf R X) (n : ℕ) :
    (nativeDerivedGlobalSections R X n).obj A ≅
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
        (nativeGodementObjectBoundedComplex R X A).obj).homology (n : ℤ) :=
  nativeAcyclicSheafResolutionComputedIso R X A (nativeGodementObjectBoundedComplex R X A)
    (nativeGodementObjectBoundedAugmentation R X A) (nativeGodementObjectTerm_acyclic R X A) n

end CodexAIGC.MixedHodge.NativeModuleSheaves
