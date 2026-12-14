import CodexAIGCGeneralMixedTotalAugmentationIso

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

/-- The original second comparison is an actual total augmented cohomology isomorphism. -/
theorem secondComparison_augmentedCohomologyMap_isIso (n : ℤ) :
    IsIso (SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap
      (f:=algebraMap (CanonicalRationalization.Carrier R) ℂ)
      (Y:=BoundedWeightedCochain.forget.obj H.native.toWeighted)
      (BoundedWeightedCochain.forgetComparison H.secondComparison)
      (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=CanonicalRationalization.Carrier R)) n) := by
  rw [BoundedWeightedCochain.augmentedWeightedCohomology_original H.secondComparison n]
  letI := H.augmentedWeightedCohomologyMap_isIso n
  infer_instance

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
