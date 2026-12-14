import CodexAIGCGeneralMixedFieldCohomology
import CodexAIGCFieldMixedTransport
import CodexAIGCCanonicalRationalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The actual original finite R-module cohomology, including its torsion. -/
def cohomologyMixed (n : ℤ) :
    letI := H.cohomology_finite n
    CanonicalRationalization.MixedHodgeStructure R (H.source.complex.homology n) := by
  letI := H.cohomology_finite n
  letI := H.rationalizedCohomology_finite n
  exact { fieldHodge := (H.cohomologyFieldMixed n).transport (H.rationalizedCohomologyEquiv n) }

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
