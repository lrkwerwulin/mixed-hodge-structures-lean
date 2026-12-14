import CodexAIGCTensorGradedSumHodgeImages
import CodexAIGCTensorGradedScalarTargetFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory HomologicalComplex Complexification
open scoped DirectSum
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance actualSumH_GE (a : ℤ) : (H.filtered.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance actualSumJ_GE (a : ℤ) : (J.filtered.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance

theorem tensorGradedSumPure_hodge_actual (m n p : ℤ) :
    letI := H.tensorGradedSum_cohomology_finite J N M m n
    (CochainCohomologySubspaces.inducedSubspace
      (CochainDirectSum.complex (fun a => CochainDirectSum.scalarComplex (H.tensorGradedFamily J m a))) n
      (H.filtered.tensorGradedComplexSumHodgeStep J.filtered N M m n p)).map
        (CochainDirectSum.sumScalarCohomologyIso (H.tensorGradedFamily J m) n).hom.hom =
      (H.tensorGradedSumPure J N M m n).hodge.step p := by
  classical
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  let Q := fun a : ℤ => (H.filtered.weightGradedHodgeFiltered a).toDoubleFiltered.tensor
    (J.filtered.weightGradedHodgeFiltered (m-a)).toDoubleFiltered N M
  have hs := CochainDirectSum.sumScalarCohomologyIso_hodge_step Q n p
  rw [H.tensorGradedSumPure_hodge_images J N M m n p]
  have he : (CochainCohomologySubspaces.inducedSubspace
      (CochainDirectSum.complex (fun a => CochainDirectSum.scalarComplex (H.tensorGradedFamily J m a))) n
      (H.filtered.tensorGradedComplexSumHodgeStep J.filtered N M m n p)).map
        (CochainDirectSum.sumScalarCohomologyIso (H.tensorGradedFamily J m) n).hom.hom =
      ⨆ a : ℤ, (((Q a).cohomologyHodge n).step p).map
        ((HomologicalComplex.homologyMap (CochainDirectSum.inclusion (H.tensorGradedFamily J m) a) n).hom.baseChange ℂ) := by
    simpa only [Q, FilteredRationalCochainComplex.tensorGradedComplexSumHodgeStep,
      CochainCohomologySubspaces.inducedSubspace] using! hs
  refine he.trans ?_
  apply iSup_congr
  intro a
  have hmap : (CochainDirectSum.cohomologyLinearEquiv (H.tensorGradedFamily J m) n).toLinearMap.comp
      (DirectSum.lof ℚ ℤ (fun a => (H.tensorGradedFamily J m a).homology n) a) =
      (HomologicalComplex.homologyMap (CochainDirectSum.inclusion (H.tensorGradedFamily J m) a) n).hom := by
    apply LinearMap.ext
    intro x
    exact CochainDirectSum.cohomologyLinearEquiv_lof (H.tensorGradedFamily J m) n a x
  rw [hmap]
  rfl
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex