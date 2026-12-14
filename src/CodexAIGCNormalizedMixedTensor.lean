import CodexAIGCTensorWeightGradedPurity
import CodexAIGCTensorWeightGradedStrictness
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]

/-- Source 3.20(2), actual total tensor in the rational identity-comparison subcase.
All normalized mixed Hodge-complex output axioms are derived from the inputs. -/
def tensor : NormalizedRationalMixedHodgeComplex.{0} where
  filtered := H.filtered.tensor J.filtered N M
  bounded_below := ⟨N+M, RationalCochainTensor.boundedBelow H.filtered.complex J.filtered.complex N M⟩
  finite_cohomology := fun n =>
    CochainTensor.unfilteredTensorCohomology_finite H.filtered.complex J.filtered.complex N M n
      H.finite_cohomology J.finite_cohomology
  graded_finite_cohomology := H.tensorWeightGraded_cohomology_finite J N M
  graded_strict_differential := H.tensorWeightGraded_differentialStrict J N M
  graded_pure_cohomology := H.tensorWeightGraded_cohomology_isPure J N M

end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
