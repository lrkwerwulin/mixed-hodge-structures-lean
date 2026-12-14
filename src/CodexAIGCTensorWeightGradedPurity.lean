import CodexAIGCTensorGradedSumActualHodge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory HomologicalComplex Complexification
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance gradedPureTensorH_GE : H.filtered.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance gradedPureTensorJ_GE : J.filtered.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)

def tensorWeightGradedCohomologyEquiv (m n : ℤ) :
    (CochainDirectSum.complex (H.tensorGradedFamily J m)).homology n ≃ₗ[ℚ]
      ((H.filtered.tensor J.filtered N M).weightGraded m).homology n :=
  ((homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℤ) n).mapIso
    (H.filtered.toWeighted.tensorIndexedGradedComplexIso J.filtered.toWeighted N M m)).toLinearEquiv

theorem tensorWeightGraded_cohomology_finite (m n : ℤ) :
    FiniteDimensional ℚ (((H.filtered.tensor J.filtered N M).weightGraded m).homology n) := by
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  exact FiniteDimensional.of_injective
    (H.tensorWeightGradedCohomologyEquiv J N M m n).symm.toLinearMap
    (H.tensorWeightGradedCohomologyEquiv J N M m n).symm.injective

theorem tensorWeightGradedCohomologyEquiv_hodge (m n p : ℤ) :
    letI := H.tensorGradedSum_cohomology_finite J N M m n
    ((H.tensorGradedSumPure J N M m n).hodge.step p).map
      ((H.tensorWeightGradedCohomologyEquiv J N M m n).baseChange ℚ ℂ _ _).toLinearMap =
      (((H.filtered.tensor J.filtered N M).weightGradedHodgeFiltered m).cohomologyHodge n).step p := by
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  have hi := H.tensorGradedSumPure_hodge_actual J N M m n p
  have ht := H.filtered.tensorGradedScalarTargetCohomologyEquiv_hodge J.filtered N M m n p
  have he : H.filtered.tensorGradedScalarTargetCohomologyEquiv J.filtered N M m n =
      (CochainDirectSum.sumScalarCohomologyIso (H.tensorGradedFamily J m) n).toLinearEquiv.trans
        ((H.tensorWeightGradedCohomologyEquiv J N M m n).baseChange ℚ ℂ _ _) := by
    simpa only [FilteredRationalCochainComplex.tensorGradedScalarTargetCohomologyEquiv,
      tensorWeightGradedCohomologyEquiv] using!
        CochainDirectSum.scalarSumTargetCohomologyEquiv_eq (H.tensorGradedFamily J m) _
          (H.filtered.toWeighted.tensorIndexedGradedComplexIso J.filtered.toWeighted N M m) n
  rw [he] at ht
  change (CochainCohomologySubspaces.inducedSubspace _ n _).map
    (((H.tensorWeightGradedCohomologyEquiv J N M m n).baseChange ℚ ℂ _ _).toLinearMap.comp
      (CochainDirectSum.sumScalarCohomologyIso (H.tensorGradedFamily J m) n).hom.hom) = _ at ht
  rw [Submodule.map_comp, hi] at ht
  exact ht

theorem tensorWeightGraded_cohomology_isPure (m n : ℤ) :
    IsPure (m+n)
      (((H.filtered.tensor J.filtered N M).weightGradedHodgeFiltered m).cohomologyHodge n) := by
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  letI := H.tensorWeightGraded_cohomology_finite J N M m n
  let E := H.tensorWeightGradedCohomologyEquiv J N M m n
  let P := (H.tensorGradedSumPure J N M m n).transport E.symm
  have hf (p : ℤ) : P.hodge.step p =
      (((H.filtered.tensor J.filtered N M).weightGradedHodgeFiltered m).cohomologyHodge n).step p := by
    change ((H.tensorGradedSumPure J N M m n).hodge.step p).comap
      (E.symm.baseChange ℚ ℂ _ _).toLinearMap = _
    have he := H.tensorWeightGradedCohomologyEquiv_hodge J N M m n p
    rw [Submodule.map_equiv_eq_comap_symm] at he
    simpa only [E, LinearEquiv.baseChange_symm] using! he
  intro p
  have hp := P.opposed p
  rw [hf, hf] at hp
  exact hp
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
