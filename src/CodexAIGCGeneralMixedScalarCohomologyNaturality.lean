import CodexAIGCGenericWeightedAugmentationNaturality
import CodexAIGCGeneralMixedCohomologyFiltrations
import CodexAIGCGeneralMixedHodgeComplexCategories
import CodexAIGCGenericScalarCohomologyNaturality

/-! Prepared actual total beta cohomology naturality from its complete raw diagram. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom
open CategoryTheory Comparison
open scoped TensorProduct
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {H G : GeneralCoefficientMixedHodgeComplex R} (f : Hom H G)

theorem cohomologyScalarEquiv_naturality (n : ℤ)
    (x : ℂ ⊗[CanonicalRationalization.Carrier R] H.rationalized.weighted.complex.homology n) :
    G.cohomologyScalarEquiv n ((f.rationalized.cohomologyLinear n).baseChange ℂ x) =
      f.native.toWeighted.cohomologyLinear n (H.cohomologyScalarEquiv n x) := by
  have hs := BoundedWeightedCochain.augmentedWeightedCohomologyMap_square
    f.secondComparison f.native.toWeighted f.second_target n
  rw [f.second_source,BoundedWeightedCochain.weightedCohomologyFunctor_map,
    BoundedWeightedCochain.weightedCohomologyFunctor_map] at hs
  let eH := BoundedWeightedCochain.scalarCohomologyTensorEquiv H.rationalized n
  let eG := BoundedWeightedCochain.scalarCohomologyTensorEquiv G.rationalized n
  have ht := BoundedWeightedCochain.scalarCohomologyTensorEquiv_naturality
    f.rationalized n (eH.symm x)
  dsimp only [eH] at ht
  simp only [LinearEquiv.apply_symm_apply] at ht
  have hi := congrArg eG.symm ht
  dsimp only [eG] at hi
  simp only [LinearEquiv.symm_apply_apply] at hi
  have hi' := congrArg (BoundedWeightedCochain.augmentedWeightedCohomologyMap
    G.secondComparison n) hi
  have he := congrArg (fun a => a (eH.symm x)) hs
  change (BoundedWeightedCochain.augmentedWeightedCohomologyMap G.secondComparison n)
    (eG.symm ((f.rationalized.cohomologyLinear n).baseChange ℂ x)) = _
  exact hi'.symm.trans he

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex.Hom