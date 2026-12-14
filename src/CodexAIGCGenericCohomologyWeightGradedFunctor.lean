import CodexAIGCGenericStablePageFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory
variable {K : Type} [Field K]

def cohomologyWeightGradedFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat K where
  obj C := ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a)
  map {C D} f := (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫
    (stablePageFunctor a n).map f ≫ (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom
  map_id C := by
    rw [CategoryTheory.Functor.map_id]
    change ((C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫ 𝟙 _) ≫
      (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom = _
    rw [Category.comp_id, Iso.inv_hom_id]
  map_comp f g := by
    simp only [CategoryTheory.Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

theorem cohomologyWeightGradedFunctor_map {C D : BoundedWeightedCochain K}
    (f : C ⟶ D) (a n : ℤ) :
    (cohomologyWeightGradedFunctor a n).map f = ModuleCat.ofHom (f.cohomologyGradedMap a n) := by
  apply (cancel_epi (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom).mp
  change (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
    ((C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫
      (stablePageFunctor a n).map f ≫ (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom) = _
  rw [Iso.hom_inv_id_assoc]
  apply ModuleCat.hom_ext
  exact f.stablePageGradedHomologyEquiv_natural a n

def stableCohomologyWeightNatIso (a n : ℤ) :
    stablePageFunctor (K:=K) a n ≅ cohomologyWeightGradedFunctor a n :=
  NatIso.ofComponents (fun C => (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso)
    (by
      intro C D f
      change (stablePageFunctor a n).map f ≫ (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom =
        (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
          ((C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫ _ )
      rw [Iso.hom_inv_id_assoc])

theorem filteredQuasiIso_inverted_cohomologyWeightGraded (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (cohomologyWeightGradedFunctor a n) := by
  intro C D f hf
  letI := filteredQuasiIso_inverted_stablePage a n f hf
  change IsIso ((C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.inv ≫
    (stablePageFunctor a n).map f ≫ (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom)
  infer_instance

end CodexAIGC.MixedHodge.BoundedWeightedCochain
