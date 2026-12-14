import CodexAIGCGeneralMixedTotalAugmentationIso
import CodexAIGCGenericGradedInjectiveStrictness

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedWeightedCohomology_weight_exact (n a : ℤ) :
    (((BoundedWeightedCochain.scalarComplex H.rationalized).weighted.cohomologyWeight n).step a).map
      (BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n).hom =
    (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a := by
  have hi : ∀ j, Function.Injective
      (BoundedWeightedCochain.augmentedWeightedCohomologyGradedLinear H.secondComparison j n) := by
    intro j
    letI := H.scalarAugmentedGradedCohomologyMap_isIso j n
    have hb := (asIso (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap
      H.secondComparison j n)).toLinearEquiv.bijective
    change Function.Bijective (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap
      H.secondComparison j n).hom at hb
    rw [BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap_hom] at hb
    exact hb.1
  have hs := strict_step_of_filteredGradedMap_injective _ _
    (BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n).hom
    (fun j => BoundedWeightedCochain.augmentedWeightedCohomology_preserves H.secondComparison n j) hi a
  letI := H.augmentedWeightedCohomologyMap_isIso n
  have hb := (asIso (BoundedWeightedCochain.augmentedWeightedCohomologyMap
    H.secondComparison n)).toLinearEquiv.bijective
  change Function.Bijective (BoundedWeightedCochain.augmentedWeightedCohomologyMap
    H.secondComparison n).hom at hb
  exact hs.trans (by rw [LinearMap.range_eq_top.mpr hb.2,top_inf_eq]; rfl)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
