import CodexAIGCNativeRestrictionBoundedGodementAugmentation
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

/-! Actual: canonical flat restriction agrees with the
actual Godement hypercohomology computation, by the genuine augmentation
square and B.18 naturality. No hypercohomology compatibility is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma restrictGodementSections_restriction_comp (C : CochainComplex.Plus (ModuleSheaf S X)) :
    (restrictSectionsComplexNatIso X f).hom.app
        ((nativeBoundedGodementTotalFunctor S X).obj C).obj ≫
      (restrictGodementSectionsNatIso X f).hom.app C.obj =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (restrictGodementTotalIso X f C.obj).hom := by
  change (restrictSectionsComplexNatIso X f).hom.app _ ≫
    ((restrictSectionsComplexNatIso X f).inv.app _ ≫ _) = _
  erw [← Category.assoc]
  change (((restrictSectionsComplexNatIso X f).app _).hom ≫
    ((restrictSectionsComplexNatIso X f).app _).inv) ≫
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (restrictGodementTotalIso X f C.obj).hom) = _
  rw [Iso.hom_inv_id, Category.id_comp]

lemma flatRestrictHypercohomologyIso_godement_square (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (flatRestrictHypercohomologyIso X f hf C n).hom ≫
      (ModuleCat.restrictScalars f).map
        (nativeGodementHypercohomologyComputedIso S X C n).hom ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars f)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
          ((nativeBoundedGodementTotalFunctor S X).obj C).obj) n).inv ≫
      homologyMap ((restrictGodementSectionsNatIso X f).hom.app C.obj) n =
    (nativeGodementHypercohomologyComputedIso R X (restrictPlus X f C) n).hom := by
  let A := (nativeBoundedGodementTotalFunctor S X).obj C
  let hA := nativeBoundedGodementTotalTerm_acyclic S X C
  let hB := restrictedBoundedGodementTotalTerm_acyclic X f C
  let hD := nativeBoundedGodementTotalTerm_acyclic R X (restrictPlus X f C)
  let U := ModuleCat.restrictScalars f
  let HR := hypercohomologyComparisonFunctor X R n
  let HS := hypercohomologyComparisonFunctor X S n
  let a : C ⟶ A := (nativeBoundedGodementTotalAugmentation S X).app C
  let e := restrictBoundedGodementTotalIso X f C
  have hflat := flatRestrictHypercohomologyIso_naturality X f hf a n
  have hcomp := flatRestrictHypercohomologyIso_acyclic_square X f hf A hA hB n
  have hnat := nativeAcyclicHypercohomologyComputedIso_naturality R X e.hom hB hD n
  have haug := restrictBoundedGodementTotalIso_hypercohomology_augmentation X f C n
  have hsections := congrArg (fun g => homologyMap g n)
    (restrictGodementSections_restriction_comp X f C)
  simp only [homologyMap_comp] at hsections
  let phi := mappedCohomologyIso U
    (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj A.obj) n
  let k := homologyMap ((restrictGodementSectionsNatIso X f).hom.app C.obj) n
  have h1 := congrArg (fun g => g ≫
    U.map (nativeAcyclicHypercohomologyComputedIso S X A hA n).hom ≫ phi.inv ≫ k)
    hflat.symm
  have h2 := congrArg (fun g => HR.map (restrictPlusMap X f a) ≫ g ≫ phi.inv ≫ k)
    hcomp
  simp only [Category.assoc] at h1 h2
  have h3 : (flatRestrictHypercohomologyIso X f hf C n).hom ≫
      U.map (nativeGodementHypercohomologyComputedIso S X C n).hom ≫
      phi.inv ≫ k =
    HR.map (restrictPlusMap X f a) ≫
      (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f A) hB n).hom ≫
      homologyMap ((restrictSectionsComplexNatIso X f).hom.app A.obj) n ≫ k := by
    change (flatRestrictHypercohomologyIso X f hf C n).hom ≫
      U.map (HS.map a ≫ (nativeAcyclicHypercohomologyComputedIso S X A hA n).hom) ≫
      phi.inv ≫ k = _
    rw [CategoryTheory.Functor.map_comp]
    have hh := h1.trans h2
    dsimp only [phi] at hh
    erw [Iso.hom_inv_id_assoc] at hh
    exact hh
  have h4 := congrArg (fun g => HR.map (restrictPlusMap X f a) ≫
    (nativeAcyclicHypercohomologyComputedIso R X (restrictPlus X f A) hB n).hom ≫ g)
    hsections
  try simp only [Category.assoc] at h4
  have h5 := congrArg (fun g => HR.map (restrictPlusMap X f a) ≫ g) hnat.symm
  try simp only [Category.assoc] at h5
  have h6 := congrArg (fun g => g ≫
    (nativeAcyclicHypercohomologyComputedIso R X _ hD n).hom) haug
  try simp only [Category.assoc] at h6
  exact h3.trans (h4.trans (h5.trans h6))
end CodexAIGC.MixedHodge.NativeSheafCoefficients
