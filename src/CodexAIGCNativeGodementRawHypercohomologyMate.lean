import CodexAIGCNativeRestrictionGodementHypercohomology
import CodexAIGCCoefficientAugmentedCohomologyAdjoint

/-! Actual: the entire raw comparison, including backward
kappa arrows and the appended genuine restriction isomorphism, has the
canonical unadjointed hypercohomology mate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma flatRestrictGodementHypercohomology_inverse_square (hf : f.Flat)
    (D : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (nativeGodementHypercohomologyComputedIso R X (restrictPlus X f D) n).hom ≫
      homologyMap ((restrictGodementSectionsNatIso X f).inv.app D.obj) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars f)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
          ((nativeBoundedGodementTotalFunctor S X).obj D).obj) n).hom =
    (flatRestrictHypercohomologyIso X f hf D n).hom ≫
      (ModuleCat.restrictScalars f).map
        (nativeGodementHypercohomologyComputedIso S X D n).hom := by
  let e := (HomologicalComplex.homologyFunctor (ModuleCat R) (.up ℤ) n).mapIso
    ((restrictGodementSectionsNatIso X f).app D.obj)
  let phi := mappedCohomologyIso (ModuleCat.restrictScalars f)
    (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
      ((nativeBoundedGodementTotalFunctor S X).obj D).obj) n
  have hs := flatRestrictHypercohomologyIso_godement_square X f hf D n
  change (flatRestrictHypercohomologyIso X f hf D n).hom ≫
      (ModuleCat.restrictScalars f).map
        (nativeGodementHypercohomologyComputedIso S X D n).hom ≫ phi.inv ≫ e.hom =
    (nativeGodementHypercohomologyComputedIso R X (restrictPlus X f D) n).hom at hs
  have hh := congrArg (fun g => g ≫ e.inv ≫ phi.hom) hs
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at hh
  exact hh.symm

lemma godementRawComparison_restriction_square (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) (n : ℤ) :
    (nativeGodementHypercohomologyComputedIso R X C n).hom ≫
      BoundedCochain.comparisonCohomologyMap (ModuleCat R) (p.godementSections X f) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars f)
        ((nativeGodementSectionsBoundedFunctor S X).obj D).complex n).hom =
    p.realize (hypercohomologyComparisonFunctor X R n)
        (hypercohomologyComparisonFunctor_inverts X R n) ≫
      (flatRestrictHypercohomologyIso X f hf D n).hom ≫
      (ModuleCat.restrictScalars f).map
        (nativeGodementHypercohomologyComputedIso S X D n).hom := by
  have hp := godementRawComparison_cohomology_square R X p n
  have hd := flatRestrictGodementHypercohomology_inverse_square X f hf D n
  have hpost := (p.map (nativeGodementSectionsBoundedFunctor R X)
    (nativeGodementSectionsBoundedFunctor_quasiIso R X)).realize_postcompose_arrow
    (BoundedCochain.cohomologyFunctor (ModuleCat R) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n)
    (godementSectionsRestrictionBoundedIso X f D).hom
    (by exact inferInstanceAs (QuasiIso ((restrictGodementSectionsNatIso X f).app D.obj).inv))
  change (nativeGodementHypercohomologyComputedIso R X C n).hom ≫
    ((p.map (nativeGodementSectionsBoundedFunctor R X)
      (nativeGodementSectionsBoundedFunctor_quasiIso R X)).postcompose
      (godementSectionsRestrictionBoundedIso X f D).hom _).realize
      (BoundedCochain.cohomologyFunctor (ModuleCat R) n)
      (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat R) n) ≫ _ = _
  rw [hpost]
  have h1 := congrArg (fun g => g ≫
    homologyMap ((restrictGodementSectionsNatIso X f).inv.app D.obj) n ≫
    (mappedCohomologyIso (ModuleCat.restrictScalars f)
      ((nativeGodementSectionsBoundedFunctor S X).obj D).complex n).hom) hp
  have h2 := congrArg (fun g => p.realize (hypercohomologyComparisonFunctor X R n)
    (hypercohomologyComparisonFunctor_inverts X R n) ≫ g) hd
  simp only [Category.assoc] at h1 h2
  exact h1.trans h2

end CodexAIGC.MixedHodge.NativeSheafCoefficients
