import CodexAIGCTensorGradedSumPure
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory Complexification
open scoped DirectSum
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance sumImagesH_GE (a : ℤ) : (H.filtered.weightGraded a).IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance sumImagesJ_GE (a : ℤ) : (J.filtered.weightGraded a).IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance
omit [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M] in
local instance sumImagesPairFinite (m a n : ℤ) : FiniteDimensional ℚ ((H.tensorGradedFamily J m a).homology n) := by
  obtain ⟨r,hr⟩ := H.bounded_below
  obtain ⟨t,ht⟩ := J.bounded_below
  letI : (H.filtered.weightGraded a).IsStrictlyGE r := H.filtered.weightGraded_isStrictlyGE a r hr
  letI : (J.filtered.weightGraded (m-a)).IsStrictlyGE t := J.filtered.weightGraded_isStrictlyGE (m-a) t ht
  exact CochainTensor.unfilteredTensorCohomology_finite _ _ r t n
    (H.graded_finite_cohomology a) (J.graded_finite_cohomology (m-a))
/-- Exact images of factor Hodge filtrations along the actual canonical direct-sum cohomology maps. -/
theorem tensorGradedSumPure_hodge_images (m n p : ℤ) :
    letI := H.tensorGradedSum_cohomology_finite J N M m n
    (H.tensorGradedSumPure J N M m n).hodge.step p =
      ⨆ a : ℤ, ((H.tensorGradedPairPure J N M m a n).hodge.step p).map
        (((CochainDirectSum.cohomologyLinearEquiv (H.tensorGradedFamily J m) n).toLinearMap.comp
          (DirectSum.lof ℚ ℤ (fun a => (H.tensorGradedFamily J m a).homology n) a)).baseChange ℂ) := by
  classical
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  simpa only [tensorGradedSumPure] using! PureFiniteSupport.transport_hodge_images
    (fun a : ℤ => H.tensorGradedPairPure J N M m a n)
    (H.tensorGradedSupport J N M m n)
    (fun a ha => H.tensorGradedSupport_spec J N M m n a ha)
    (CochainDirectSum.cohomologyLinearEquiv (H.tensorGradedFamily J m) n) p
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex