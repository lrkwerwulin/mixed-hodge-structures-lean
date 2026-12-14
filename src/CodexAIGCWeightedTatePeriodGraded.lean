import CodexAIGCWeightedTatePeriod

/-! Prepared, unverified: the literal period on native GrW is exactly the
period chain automorphism. Its Hn action and preservation of every complex
subspace follow from actual quotient generators, not compatibility fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory

theorem periodIso_graded_hom (D : BoundedWeightedCochain ℂ) (k a : ℤ) :
    (periodIso D k).hom.weightGradedMap a =
      (TatePeriodAction.complexIso (D.weighted.weightGraded a) k).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := ((D.weighted.weight i).gradedDenominator a).mkQ_surjective x
  change gradedClass ((D.weighted.weight i).step a) ((D.weighted.weight i).step (a-1))
    (TateComplexLattice.period k • v) = _
  exact (gradedClass _ _).map_smul _ _

theorem periodIso_graded_cohomology (D : BoundedWeightedCochain ℂ) (k a n : ℤ)
    (x : (D.weighted.weightGraded a).homology n) :
    (HomologicalComplex.homologyMap ((periodIso D k).hom.weightGradedMap a) n).hom x =
      TateComplexLattice.period k • x := by
  rw [periodIso_graded_hom]
  exact TatePeriodAction.cohomologyMap_apply _ k n x

theorem periodIso_graded_cohomology_submodule (D : BoundedWeightedCochain ℂ)
    (k a n : ℤ) (P : Submodule ℂ ((D.weighted.weightGraded a).homology n)) :
    P.map (HomologicalComplex.homologyMap
      ((periodIso D k).hom.weightGradedMap a) n).hom = P := by
  have h : (HomologicalComplex.homologyMap
      ((periodIso D k).hom.weightGradedMap a) n).hom =
        (TatePeriodAction.equiv ((D.weighted.weightGraded a).homology n) k).toLinearMap := by
    ext x
    exact periodIso_graded_cohomology D k a n x
  rw [h]
  exact TatePeriodAction.map_submodule _ k P

end CodexAIGC.MixedHodge.BoundedWeightedCochain