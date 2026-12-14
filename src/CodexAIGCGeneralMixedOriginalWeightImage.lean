import CodexAIGCGeneralMixedOriginalCohomologyFiltrations
import CodexAIGCGenericCohomologyWeightRange

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The actual cohomology of W_(m-n) maps into the rationalization of the original cohomology. -/
def cohomologyWeightInclusion (n m : ℤ) :
    (H.rationalized.weighted.weightSubcomplex (m-n)).homology n →ₗ[CanonicalRationalization.Carrier R]
      (CanonicalRationalization.Carrier R ⊗[R] H.source.complex.homology n) :=
  (H.rationalizedCohomologyEquiv n).symm.toLinearMap.comp
    ((H.rationalized.weighted.weightInclusion (m-n)).cohomologyLinear n)

theorem cohomologyMixed_weight_image (n m : ℤ) :
    letI := H.cohomology_finite n
    (H.cohomologyMixed n).weight.step m = LinearMap.range (H.cohomologyWeightInclusion n m) := by
  letI := H.cohomology_finite n
  rw [H.cohomologyMixed_weight_step,
    H.rationalized.weighted.cohomologyWeight_eq_range_inclusion]
  rw [cohomologyWeightInclusion,LinearMap.range_comp,Submodule.map_equiv_eq_comap_symm]
  rfl

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
