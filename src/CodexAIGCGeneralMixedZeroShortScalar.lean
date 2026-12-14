import CodexAIGCGenericZeroAugmentedShort
import CodexAIGCGeneralMixedScalarVanishing

/-! Prepared and unverified: the actual spectral κ/counit scalar map on
zero-differential short-complex homology agrees with its genuine middle map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem zeroSpectralShort_scalar_square (t : ℕ) (a n : ℤ)
    (hd : H.rationalized.weighted.spectralDifferential (t+1) a n = 0)
    (hi : H.rationalized.weighted.spectralIncoming (t+1) a n = 0) :
    let K := CanonicalRationalization.Carrier R
    let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)
    letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
    let T := H.rationalized.weighted.pageShortComplex (t+1) a n
    let U := H.native.bifiltered.toWeightedCochainComplex.pageShortComplex (t+1) a n
    let hdU := H.native_positive_differential_eq_zero t a n hd
    let hiU := H.native_positive_incoming_eq_zero t a n hi
    ((ModuleShortHomologyClasses.zeroShortHomologyEquiv U hiU hdU).toLinearMap.comp
      (ShortComplex.homologyMap (BoundedWeightedCochain.augmentedSpectralShortComparison
        (algebraMap K ℂ) H.secondComparison t a n)).hom).comp
          (ShortComplexScalarCycles.tensorQuotientHomologyEquiv hf T).toLinearMap =
    (H.positivePageScalarEquiv t a n).toLinearMap.comp
      ((H.rationalized.weighted.vanishingPageCohomologyEquiv (t+1) a n hd hi).baseChange K ℂ).toLinearMap := by
  let K := CanonicalRationalization.Carrier R
  let hf := FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)
  letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
  have hs := ModuleShortHomologyClasses.zeroAugmentedShort_square hf
    (H.rationalized.weighted.pageShortComplex (t+1) a n)
    (H.native.bifiltered.toWeightedCochainComplex.pageShortComplex (t+1) a n)
    (BoundedWeightedCochain.augmentedSpectralShortComparison
      (algebraMap K ℂ) H.secondComparison t a n)
    hi hd (H.native_positive_incoming_eq_zero t a n hi)
    (H.native_positive_differential_eq_zero t a n hd)
  rw [BoundedWeightedCochain.augmentedSpectralShortComparison_middle] at hs
  exact hs

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
