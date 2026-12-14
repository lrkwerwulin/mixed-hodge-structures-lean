import CodexAIGCTensorGradedSumCohomology
import CodexAIGCPureFiniteSupportTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory Complexification
open scoped DirectSum
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance sumPureH_GE (a : ℤ) : (H.filtered.weightGraded a).IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance sumPureJ_GE (a : ℤ) : (J.filtered.weightGraded a).IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance
/-- A genuine pure structure on actual weight-pair sum cohomology, derived from finite support and HC tensor purity. Its actual F identification is separate. -/
def tensorGradedSumPure (m n : ℤ) :
    letI := H.tensorGradedSum_cohomology_finite J N M m n
    PureHodgeStructure ((CochainDirectSum.complex (H.tensorGradedFamily J m)).homology n) (m+n) := by
  classical
  letI := H.tensorGradedSum_cohomology_finite J N M m n
  letI (a : ℤ) : FiniteDimensional ℚ ((H.tensorGradedFamily J m a).homology n) :=
    CochainTensor.unfilteredTensorCohomology_finite _ _ N M n
      (H.graded_finite_cohomology a) (J.graded_finite_cohomology (m-a))
  exact PureFiniteSupport.transport
    (fun a : ℤ => H.tensorGradedPairPure J N M m a n)
    (H.tensorGradedSupport J N M m n)
    (fun a ha => H.tensorGradedSupport_spec J N M m n a ha)
    (CochainDirectSum.cohomologyLinearEquiv (H.tensorGradedFamily J m) n)
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex