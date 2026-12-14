import CodexAIGCGeneralMixedNativeFStrictness
import CodexAIGCGradedFiltrationCohomologyEquivalence

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def nativeGradedFiltrationCohomologyEquiv (p n : ℤ) :
    (H.native.bifiltered.gradedFiltrationComplex p).complex.homology n ≃ₗ[ℂ]
      GradedQuotient ((H.native.bifiltered.cohomologyFiltration n).step p)
        ((H.native.bifiltered.cohomologyFiltration n).step (p+1)) :=
  H.native.bifiltered.gradedFiltrationCohomologyEquiv H.nativePageDifferentialStrict_all p n

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
