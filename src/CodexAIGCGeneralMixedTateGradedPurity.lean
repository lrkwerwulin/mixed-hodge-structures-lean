import Mathlib.Algebra.Algebra.Rat
import CodexAIGCLiteralTateGradedScalarSquare
import CodexAIGCGeneralCoefficientMixedHodgeComplex

/-! Prepared, unverified: defining graded Tate purity is derived from the
actual old Grβ purity, the actual scalar square and the native F image formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace CodexAIGC.MixedHodge.CanonicalRationalization
instance tateCharZero (R : Subring ℝ) [HasField R] : CharZero (Carrier R) where
  cast_injective m n h := by
    apply Nat.cast_injective (R:=ℝ)
    simpa only [map_natCast] using congrArg (realMap R) h
end CodexAIGC.MixedHodge.CanonicalRationalization
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison BoundedWeightedCochain WeightedSourceComparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]

def tateSecondComparisonGradedIso (H : GeneralCoefficientMixedHodgeComplex R) (k a : ℤ) :
    (WeightedSourceComparison.graded (RationalTateTensor.bounded H.rationalized k)
      (H.native.tateReindex k) (literalTateComparison H.secondComparison k) a).IsAugmentedPseudoIso
        (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
          (K:=CanonicalRationalization.Carrier R)) := fun n =>
  literalTate_graded_augmentation_isIso H.rationalized H.native H.secondComparison
    (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
      (K:=CanonicalRationalization.Carrier R)) k a n (H.secondComparison_graded_iso (a+2*k) n)

theorem tate_graded_cohomology_pure (H : GeneralCoefficientMixedHodgeComplex R)
    (k a n : ℤ) : IsRealPure (a+n)
    (FieldCoefficientHodgeComplexData.realInducedFiltration
      (WeightedSourceComparison.graded (RationalTateTensor.bounded H.rationalized k)
        (H.native.tateReindex k) (literalTateComparison H.secondComparison k) a)
      (H.tateSecondComparisonGradedIso k a) n) := by
  let b := WeightedSourceComparison.graded (RationalTateTensor.bounded H.rationalized k)
    (H.native.tateReindex k) (literalTateComparison H.secondComparison k) a
  let b' := WeightedSourceComparison.graded H.rationalized H.native H.secondComparison (a+2*k)
  let eK := (RationalTateTensor.gradedCohomologyBasisIso H.rationalized k a n).toLinearEquiv
  let eC := H.native.tateGradedCohomologyPeriodEquiv k a n
  have hs := FieldCoefficientHodgeComplexData.cohomologyEquiv_square_of_augmentation_square
    b b' (H.tateSecondComparisonGradedIso k a) (H.secondComparison_graded_iso (a+2*k)) n eK eC
    (literalTate_graded_augmentation_basis_square H.rationalized H.native H.secondComparison
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat
        (K:=CanonicalRationalization.Carrier R)) k a n)
  have hp := FieldCoefficientHodgeComplexData.realInducedFiltration_pure_transport
    b b' (H.tateSecondComparisonGradedIso k a) (H.secondComparison_graded_iso (a+2*k))
    n k (a+2*k+n) eK eC hs
    (fun p => H.native.tateGradedCohomologyPeriodEquiv_hodge k a n p)
    (H.graded_cohomology_pure (a+2*k) n)
  convert hp using 1
  omega

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
