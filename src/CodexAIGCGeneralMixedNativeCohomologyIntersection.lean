import CodexAIGCGeneralMixedNativeCohomologyStrictness
import CodexAIGCGenericCohomologyFiltrationRange

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeCohomology_bifiltration_eq_image (p n a : ℤ) :
    (H.native.bifiltered.cohomologyFiltration n).step p ⊓
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a =
    (((H.native.bifiltered.filtrationWeightedSubcomplex p).cohomologyWeight n).step a).map
      ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyLinear n) := by
  rw [H.native.bifiltered.cohomologyFiltration_eq_range_inclusion p n]
  exact ((H.nativeFiltrationCohomology_injective_and_weight_strict p n).2 a).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex