import CodexAIGCNativeRestrictionCanonicalGodementAugmentation
import CodexAIGCNativeGodementComparisonCohomology
import CodexAIGCNativeAcyclicRestrictionComputationSquare

/-! Actual: the whole augmentation square is lifted to the
actual bounded category, and restricted Godement terms are genuinely
Gamma-acyclic by their actual total comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictBoundedGodementTotalIso (C : CochainComplex.Plus (ModuleSheaf S X)) :
    restrictPlus X f ((nativeBoundedGodementTotalFunctor S X).obj C) ≅
      (nativeBoundedGodementTotalFunctor R X).obj (restrictPlus X f C) where
  hom := ObjectProperty.homMk (restrictGodementTotalIso X f C.obj).hom
  inv := ObjectProperty.homMk (restrictGodementTotalIso X f C.obj).inv
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    exact (restrictGodementTotalIso X f C.obj).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact (restrictGodementTotalIso X f C.obj).inv_hom_id

lemma restrictBoundedGodementTotalIso_augmentation
    (C : CochainComplex.Plus (ModuleSheaf S X)) :
    restrictPlusMap X f ((nativeBoundedGodementTotalAugmentation S X).app C) ≫
      (restrictBoundedGodementTotalIso X f C).hom =
    (nativeBoundedGodementTotalAugmentation R X).app (restrictPlus X f C) := by
  apply ObjectProperty.hom_ext
  exact restrictGodementTotalIso_canonical_augmentation X f C.obj

lemma restrictedBoundedGodementTotalTerm_acyclic
    (C : CochainComplex.Plus (ModuleSheaf S X)) (i : ℤ) :
    NativeGlobalSectionsAcyclic R X
      ((restrictPlus X f ((nativeBoundedGodementTotalFunctor S X).obj C)).obj.X i) := by
  let e := (HomologicalComplex.eval (ModuleSheaf R X) (.up ℤ) i).mapIso
    (restrictGodementTotalIso X f C.obj)
  exact nativeGlobalSectionsAcyclic_of_iso R X e.symm
    (nativeBoundedGodementTotalTerm_acyclic R X (restrictPlus X f C) i)

lemma restrictBoundedGodementTotalIso_hypercohomology_augmentation
    (C : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (hypercohomologyComparisonFunctor X R n).map
        (restrictPlusMap X f ((nativeBoundedGodementTotalAugmentation S X).app C)) ≫
      (hypercohomologyComparisonFunctor X R n).map
        (restrictBoundedGodementTotalIso X f C).hom =
    (hypercohomologyComparisonFunctor X R n).map
      ((nativeBoundedGodementTotalAugmentation R X).app (restrictPlus X f C)) := by
  rw [← CategoryTheory.Functor.map_comp, restrictBoundedGodementTotalIso_augmentation]

end CodexAIGC.MixedHodge.NativeSheafCoefficients
