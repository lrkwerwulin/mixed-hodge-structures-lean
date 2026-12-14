import CodexAIGCNativeCanonicalGodementGradedFunctor

/-! Actual: the canonical direct-range frontend and the
existing native weighted Godement frontend represent the same actual
complex and the same actual weight subspaces. Their identity chain maps
supply an honest natural isomorphism, including the graded maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open CategoryTheory NativeModuleSheaves ModuleSubcomplexFiltrations Comparison
variable {K : Type} [Field K] {X : TopCat}

lemma BoundedFiltered.canonicalGodementWeighted_step (C : BoundedFiltered K X) (i a : ℤ) :
    (C.canonicalGodementWeighted.weighted.weight i).step a =
      (C.godementSectionsWeighted.weighted.weight i).step a := by
  rw [C.godementSectionsWeighted_step]
  rfl

def BoundedFiltered.canonicalGodementWeightedIso (C : BoundedFiltered K X) :
    C.canonicalGodementWeighted ≅ C.godementSectionsWeighted where
  hom := {
    chainMap := 𝟙 _
    weight_preserves i a := by
      rw [C.canonicalGodementWeighted_step]
      simp }
  inv := {
    chainMap := 𝟙 _
    weight_preserves i a := by
      rw [C.canonicalGodementWeighted_step]
      simp }
  hom_inv_id := by
    apply WeightedCochainComplex.Map.ext
    exact Category.id_comp _
  inv_hom_id := by
    apply WeightedCochainComplex.Map.ext
    exact Category.id_comp _

def canonicalGodementWeightedNatIso :
    canonicalGodementWeightedFunctor (K := K) (X := X) ≅
      godementSectionsWeightedFunctor :=
  NatIso.ofComponents BoundedFiltered.canonicalGodementWeightedIso (fun g => by
    apply WeightedCochainComplex.Map.ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

lemma godementSectionsWeightedFunctor_filteredQuasiIso
    {C D : BoundedFiltered K X} (g : C ⟶ D)
    (hg : FilteredQuasiIso K X g) :
    BoundedWeightedCochain.filteredQuasiIso
      (godementSectionsWeightedFunctor.map g) := by
  intro a
  let eC := (BoundedCochain.forget (ModuleCat K)).mapIso
    ((BoundedWeightedCochain.gradedFunctor a).mapIso C.canonicalGodementWeightedIso)
  let eD := (BoundedCochain.forget (ModuleCat K)).mapIso
    ((BoundedWeightedCochain.gradedFunctor a).mapIso D.canonicalGodementWeightedIso)
  letI : QuasiIso ((canonicalGodementWeightedFunctor.map g).weightGradedMap a) :=
    canonicalGodementWeightedFunctor_filteredQuasiIso g hg a
  have hn : eC.hom ≫ (godementSectionsWeightedFunctor.map g).weightGradedMap a =
      (canonicalGodementWeightedFunctor.map g).weightGradedMap a ≫ eD.hom := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := (C.canonicalGodementWeighted.weighted.weight i).gradedDenominator a
      |>.mkQ_surjective z
    rfl
  have he : (godementSectionsWeightedFunctor.map g).weightGradedMap a =
      eC.inv ≫ (canonicalGodementWeightedFunctor.map g).weightGradedMap a ≫ eD.hom := by
    have hh := congrArg (fun m => eC.inv ≫ m) hn
    simpa only [CategoryTheory.Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc] using hh
  rw [he]
  infer_instance

end CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
