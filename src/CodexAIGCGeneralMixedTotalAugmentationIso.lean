import CodexAIGCGenericAugmentedCohomologyGradedMap
import CodexAIGCGenericWeightedAugmentationIdentity
import CodexAIGCGenericGradedSurjectivity

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedWeightedCohomologyMap_isIso (n : ℤ) :
    IsIso (BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n) := by
  have hb : ∀ a, Function.Bijective
      (BoundedWeightedCochain.augmentedWeightedCohomologyGradedLinear H.secondComparison a n) := by
    intro a
    letI := H.scalarAugmentedGradedCohomologyMap_isIso a n
    have h := (asIso (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap
      H.secondComparison a n)).toLinearEquiv.bijective
    change Function.Bijective (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap H.secondComparison a n).hom at h
    rw [BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap_hom] at h
    exact h
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact injective_of_filteredGradedMap_injective _ _ _
      (fun j => BoundedWeightedCochain.augmentedWeightedCohomology_preserves H.secondComparison n j)
      (fun a => (hb a).1)
  · exact surjective_of_filteredGradedMap_surjective _ _ _
      (fun j => BoundedWeightedCochain.augmentedWeightedCohomology_preserves H.secondComparison n j)
      (fun a => (hb a).2)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
