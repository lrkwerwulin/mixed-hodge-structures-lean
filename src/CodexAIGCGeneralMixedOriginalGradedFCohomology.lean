import CodexAIGCGeneralMixedNativeGradedFCohomology
import CodexAIGCGeneralMixedOriginalCohomologyFiltrations
import CodexAIGCFilteredGradedEquivalence

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The actual original complex cohomology GrF quotient, compared with native GrF. -/
def originalCohomologyGradedHodgeEquiv (p n : ℤ) :
    letI := H.cohomology_finite n
    GradedQuotient ((H.cohomologyMixed n).hodge.step p)
      ((H.cohomologyMixed n).hodge.step (p+1)) ≃ₗ[ℂ]
      GradedQuotient ((H.native.bifiltered.cohomologyFiltration n).step p)
        ((H.native.bifiltered.cohomologyFiltration n).step (p+1)) := by
  letI := H.cohomology_finite n
  exact filteredGradedEquiv (H.cohomologyMixed n).hodge
    (H.native.bifiltered.cohomologyFiltration n) (H.cohomologyNativeEquiv n)
    (H.cohomologyMixed_native_hodge_step n) p

/-- Hn of the genuine native GrF complex equals GrF of the original R-cohomology
complexification. Original torsion is retained in the coefficient module. -/
def nativeGradedFiltrationOriginalCohomologyEquiv (p n : ℤ) :
    letI := H.cohomology_finite n
    (H.native.bifiltered.gradedFiltrationComplex p).complex.homology n ≃ₗ[ℂ]
      GradedQuotient ((H.cohomologyMixed n).hodge.step p)
        ((H.cohomologyMixed n).hodge.step (p+1)) := by
  letI := H.cohomology_finite n
  exact (H.nativeGradedFiltrationCohomologyEquiv p n).trans
    (H.originalCohomologyGradedHodgeEquiv p n).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex