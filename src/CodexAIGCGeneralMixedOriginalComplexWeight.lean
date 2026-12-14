import CodexAIGCGeneralMixedOriginalWeightImage
import CodexAIGCNativeCoefficientGradedComparison

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem cohomologyMixed_native_weight_step (n m : ℤ) :
    letI := H.cohomology_finite n
    ((H.cohomologyMixed n).complexWeight.step m).map (H.cohomologyNativeEquiv n).toLinearMap =
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (m-n) := by
  letI := H.cohomology_finite n
  letI := H.rationalizedCohomology_finite n
  let E0 := (coefficientFieldComplexEquiv (R:=R) (K:=CanonicalRationalization.Carrier R)
    (V:=H.source.complex.homology n)).symm.trans
      ((H.rationalizedCohomologyEquiv n).baseChange (CanonicalRationalization.Carrier R) ℂ)
  have hw : (H.cohomologyMixed n).complexWeight.step m =
      (((H.rationalized.weighted.cohomologyWeight n).step (m-n)).baseChange ℂ).comap E0.toLinearMap := by
    change ((((H.rationalized.weighted.cohomologyWeight n).step (m-n)).comap
      (H.rationalizedCohomologyEquiv n).toLinearMap).baseChange ℂ).comap
        (coefficientFieldComplexEquiv (R:=R) (K:=CanonicalRationalization.Carrier R)
          (V:=H.source.complex.homology n)).symm.toLinearMap = _
    rw [field_baseChange_comap_equiv]
    rfl
  rw [hw]
  change (((((H.rationalized.weighted.cohomologyWeight n).step (m-n)).baseChange ℂ).comap
      E0.toLinearMap).map ((H.cohomologyScalarEquiv n).toLinearMap.comp E0.toLinearMap)) = _
  rw [Submodule.map_comp,Submodule.map_comap_eq_of_surjective E0.surjective]
  exact H.cohomologyScalarEquiv_weight_exact n (m-n)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
