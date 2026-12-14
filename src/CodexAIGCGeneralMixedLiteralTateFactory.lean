import CodexAIGCGeneralMixedTateGradedPurity
import CodexAIGCLiteralTateFirstAugmentation

/-! Prepared, unverified: literal original-R Tate tensor MHC factory. The
original tensor complex keeps torsion; cohomology finiteness alone is needed.
Both full raw alpha/beta diagrams include the actual lattice/basis and period. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison BoundedWeightedCochain
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def literalTate (H : GeneralCoefficientMixedHodgeComplex R) (k : ℤ) :
    GeneralCoefficientMixedHodgeComplex R where
  source := IntegerTateTensor.bounded R k H.source
  cohomology_finite n := by
    letI := H.cohomology_finite n
    exact IntegerTateTensor.bounded_cohomology_finite R k H.source n
  rationalized := RationalTateTensor.bounded H.rationalized k
  native := H.native.tateReindex k
  firstComparison := literalTateFirstComparison H.firstComparison k
  firstComparison_iso := literalTateFirstComparison_augmentedIso H.firstComparison
    (GeneralCoefficientMixedHodgeComplexData.rationalization_algebraMap_flat R) H.firstComparison_iso k
  secondComparison := literalTateComparison H.secondComparison k
  secondComparison_graded_iso := H.tateSecondComparisonGradedIso k
  graded_cohomology_finite a n := by
    letI : Module.Finite (CanonicalRationalization.Carrier R)
        ((H.rationalized.weighted.weightGraded (a+2*k)).homology n) :=
      H.graded_cohomology_finite (a+2*k) n
    exact RationalTateTensor.graded_cohomology_finite H.rationalized k a n
  graded_differential_strict a := H.native.tateGraded_differentialStrict k a
    (H.graded_differential_strict (a+2*k))
  graded_cohomology_pure := H.tate_graded_cohomology_pure k

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
