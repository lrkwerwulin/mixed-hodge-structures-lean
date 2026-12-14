import CodexAIGCNativeRestrictionGlobalSections

/-! Actual: the canonical global-sections scalar mate is
adjoint to the genuine sheaf-extension unit through the actual restriction
of global sections. No comparison-isomorphism hypothesis occurs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma globalSectionsScalarComparisonNat_adjoint_unit
    (A : NativeModuleSheaves.ModuleSheaf R X) :
    ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _)
        ((globalSectionsScalarComparisonNat X f).app A) =
      (NativeModuleSheaves.nativeGlobalSections R X).map (unit X f A) ≫
        (restrictGlobalSectionsIso X f).hom.app ((extend X f).obj A) := by
  let adj := ModuleCat.extendRestrictScalarsAdj f
  unfold globalSectionsScalarComparisonNat restrictGlobalSectionsIso
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.comp_obj]
  rw [← Category.assoc, adj.homEquiv_naturality_right, adj.homEquiv_naturality_left]
  simp only [wholeSectionsScalarComparisonNat, wholeSectionsScalarComparison,
    adj, Equiv.apply_symm_apply, restrictWholeSectionsIso, NatIso.ofComponents_hom_app,
    Iso.refl_hom, Category.assoc, Functor.comp_obj, Category.id_comp, Iso.symm_hom]
  have h := (globalSectionsWholeIso X R).hom.naturality (unit X f A)
  change (NativeModuleSheaves.nativeGlobalSections R X).map (unit X f A) ≫
      (globalSectionsWholeIso X R).hom.app ((restrict X f).obj ((extend X f).obj A)) =
    (globalSectionsWholeIso X R).hom.app A ≫
      (unit X f A).hom.app (op (⊤ : Opens X)) at h
  simpa only [Category.assoc] using congrArg
    (fun t => t ≫ (ModuleCat.restrictScalars f).map
      ((globalSectionsWholeIso X S).inv.app ((extend X f).obj A))) h.symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients




