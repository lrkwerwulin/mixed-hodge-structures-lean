import CodexAIGCNativeCanonicalGodementWeightedFrontend
import CodexAIGCNativeSheafWeightedComparisonGrading

/-! Actual: the canonical range-weighted Godement frontend
has a genuine graded natural isomorphism and preserves filtered quasi-isomorphisms.
Only the already proved bounded Godement computation is used; Gamma is not
asserted to be globally exact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory CategoryTheory.Limits NativeModuleSheaves
  ModuleSubcomplexFiltrations ExactFunctorFiltrations Comparison
variable {K : Type} [Field K] {X : TopCat}

lemma BoundedFiltered.canonicalGodementGradedIso_naturality
    {C D : BoundedFiltered K X} (g : C ⟶ D) (a : ℤ) :
    (C.canonicalGodementGradedIso a).hom ≫
      (nativeGodementSectionsComplexFunctor K X).map (g.gradedMap a) =
    ((canonicalGodementWeightedFunctor.map g).weightGradedMap a) ≫
      (D.canonicalGodementGradedIso a).hom := by
  classical
  let NC := Classical.choose C.boundedBelow
  let ND := Classical.choose D.boundedBelow
  letI := Classical.choose_spec C.boundedBelow
  letI := Classical.choose_spec D.boundedBelow
  let cC := categoricalRangeWeightGradedIso C.canonicalGodementWeightSteps
    C.canonicalGodementWeightSteps_monotone C.canonicalGodementWeightSteps_bounded a
  let cD := categoricalRangeWeightGradedIso D.canonicalGodementWeightSteps
    D.canonicalGodementWeightSteps_monotone D.canonicalGodementWeightSteps_bounded a
  have hp := categoricalRangeWeightGradedIso_naturality
    C.canonicalGodementWeightSteps D.canonicalGodementWeightSteps
    C.canonicalGodementWeightSteps_monotone D.canonicalGodementWeightSteps_monotone
    C.canonicalGodementWeightSteps_bounded D.canonicalGodementWeightSteps_bounded
    ((nativeGodementSectionsComplexFunctor K X).map g.chainMap)
    (godementMappedWeightLayer g) (godementMappedWeightLayer_arrow g) a
  have hpi : cC.inv ≫ godementMappedCategoricalGradedMap g a =
      (canonicalGodementWeightedFunctor.map g).weightGradedMap a ≫ cD.inv := by
    have hp' : cC.hom ≫ (canonicalGodementWeightedFunctor.map g).weightGradedMap a =
        godementMappedCategoricalGradedMap g a ≫ cD.hom := by
      unfold godementMappedCategoricalGradedMap
      exact hp
    have hh := congrArg (fun t => cC.inv ≫ t ≫ cD.inv) hp'
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using hh.symm
  have hq := Increasing.nativeGodementSectionsGradedIso_naturality g NC ND a
  have h₁ : (cC.inv ≫ (C.weight.nativeGodementSectionsGradedIso a NC).hom) ≫
        (nativeGodementSectionsComplexFunctor K X).map (g.gradedMap a) =
      (cC.inv ≫ godementMappedCategoricalGradedMap g a) ≫
        (D.weight.nativeGodementSectionsGradedIso a ND).hom :=
    Eq.trans (Category.assoc _ _ _)
      (Eq.trans (congrArg (fun m => cC.inv ≫ m) hq) (Category.assoc _ _ _).symm)
  have h₂ := congrArg
    (fun m => m ≫ (D.weight.nativeGodementSectionsGradedIso a ND).hom) hpi
  exact Eq.trans h₁ (Eq.trans h₂ (Category.assoc _ _ _))

def canonicalGodementGradedNatIso (a : ℤ) :
    canonicalGodementWeightedFunctor (K := K) (X := X) ⋙
      BoundedWeightedCochain.gradedFunctor a ≅
    weightedGradedPlusFunctor a ⋙ nativeGodementSectionsBoundedFunctor K X :=
  NatIso.ofComponents
    (fun C => {
      hom := (C.canonicalGodementGradedIso a).hom
      inv := (C.canonicalGodementGradedIso a).inv
      hom_inv_id := (C.canonicalGodementGradedIso a).hom_inv_id
      inv_hom_id := (C.canonicalGodementGradedIso a).inv_hom_id })
    (fun g => (BoundedFiltered.canonicalGodementGradedIso_naturality g a).symm)

lemma canonicalGodementWeightedFunctor_filteredQuasiIso
    {C D : BoundedFiltered K X} (g : C ⟶ D)
    (hg : FilteredQuasiIso K X g) :
    BoundedWeightedCochain.filteredQuasiIso
      (canonicalGodementWeightedFunctor.map g) := by
  intro a
  let eC := C.canonicalGodementGradedIso a
  let eD := D.canonicalGodementGradedIso a
  let t := (nativeGodementSectionsComplexFunctor K X).map (g.gradedMap a)
  letI : QuasiIso t := nativeGodementSectionsBoundedFunctor_quasiIso K X
    ((weightedGradedPlusFunctor a).map g) (hg a)
  have he : (canonicalGodementWeightedFunctor.map g).weightGradedMap a =
      eC.hom ≫ t ≫ eD.inv := by
    have h₀ : eC.hom ≫ t =
        (canonicalGodementWeightedFunctor.map g).weightGradedMap a ≫ eD.hom :=
      BoundedFiltered.canonicalGodementGradedIso_naturality g a
    have h := congrArg (fun m => m ≫ eD.inv) h₀
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h.symm
  rw [he]
  infer_instance

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
