import CodexAIGCGeneralMixedOriginalGradedFCohomology
import CodexAIGCGenericCohomologyFiltrationRange

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The original complex Hodge filtration is the actual native filtered cohomology image. -/
theorem originalCohomology_hodge_eq_range (p n : ℤ) :
    letI := H.cohomology_finite n
    (H.cohomologyMixed n).hodge.step p =
      LinearMap.range ((H.cohomologyNativeEquiv n).symm.toLinearMap.comp
        ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyLinear n)) := by
  letI := H.cohomology_finite n
  rw [filteredEquiv_step_eq_comap (H.cohomologyMixed n).hodge
    (H.native.bifiltered.cohomologyFiltration n) (H.cohomologyNativeEquiv n)
    (H.cohomologyMixed_native_hodge_step n) p,
    H.native.bifiltered.cohomologyFiltration_eq_range_inclusion p n]
  ext x
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y,?_⟩
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
      using congrArg (H.cohomologyNativeEquiv n).symm hy
  · rintro ⟨y,rfl⟩
    exact ⟨y,by simp⟩

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex