import CodexAIGCGeneralMixedOriginalCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The canonical original complex carrier comparison: scalar associativity, alpha, then beta. -/
def cohomologyNativeEquiv (n : ℤ) :
    letI := H.cohomology_finite n
    ℂ ⊗[R] H.source.complex.homology n ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.complex.homology n := by
  letI := H.cohomology_finite n
  exact (coefficientFieldComplexEquiv (R:=R) (K:=CanonicalRationalization.Carrier R)
    (V:=H.source.complex.homology n)).symm.trans
      (((H.rationalizedCohomologyEquiv n).baseChange (CanonicalRationalization.Carrier R) ℂ).trans
        (H.cohomologyScalarEquiv n))

theorem cohomologyMixed_native_hodge_step (n p : ℤ) :
    letI := H.cohomology_finite n
    ((H.cohomologyMixed n).hodge.step p).map (H.cohomologyNativeEquiv n).toLinearMap =
      (H.native.bifiltered.cohomologyFiltration n).step p := by
  letI := H.cohomology_finite n
  letI := H.rationalizedCohomology_finite n
  change (((H.native.bifiltered.cohomologyFiltration n).step p).comap
    (H.cohomologyNativeEquiv n).toLinearMap).map (H.cohomologyNativeEquiv n).toLinearMap = _
  exact Submodule.map_comap_eq_of_surjective (H.cohomologyNativeEquiv n).surjective _

theorem cohomologyMixed_weight_step (n k : ℤ) :
    letI := H.cohomology_finite n
    (H.cohomologyMixed n).weight.step k =
      ((H.rationalized.weighted.cohomologyWeight n).step (k-n)).comap
        (H.rationalizedCohomologyEquiv n).toLinearMap := rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
