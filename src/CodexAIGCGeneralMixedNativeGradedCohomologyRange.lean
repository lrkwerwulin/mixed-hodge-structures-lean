import CodexAIGCGeneralMixedNativeCohomologyIntersection
import CodexAIGCGenericGradedMapRange

noncomputable section
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem nativeCohomology_graded_hodge_eq_range (p n a : ℤ) :
    (((H.native.bifiltered.cohomologyFiltration n).step p ⊓
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).comap
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a).subtype).map
      (gradedClass ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a)
        ((H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step (a-1))) =
    LinearMap.range ((H.native.bifiltered.filtrationWeightedInclusion p).cohomologyGradedMap a n) := by
  rw [H.nativeCohomology_bifiltration_eq_image p n a]
  exact (filteredGradedMap_range _ _ _ _ a).symm

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex