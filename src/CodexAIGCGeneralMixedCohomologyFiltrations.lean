import CodexAIGCGeneralMixedAugmentationWeightExact
import CodexAIGCGenericScalarGradedCohomology
import CodexAIGCGeneralMixedNativeGradedHodgeFiltration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def cohomologyScalarEquiv (n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R] H.rationalized.weighted.complex.homology n ≃ₗ[ℂ]
      H.native.bifiltered.toWeightedCochainComplex.complex.homology n := by
  letI := H.augmentedWeightedCohomologyMap_isIso n
  exact (BoundedWeightedCochain.scalarCohomologyTensorEquiv H.rationalized n).symm.trans
    (asIso (BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n)).toLinearEquiv

def rationalizedCohomologyHodge (n : ℤ) :
    DecreasingFiltration ℂ
      (ℂ ⊗[CanonicalRationalization.Carrier R] H.rationalized.weighted.complex.homology n) :=
  (H.native.bifiltered.cohomologyFiltration n).comap (H.cohomologyScalarEquiv n).toLinearMap
    (H.cohomologyScalarEquiv n).injective

theorem rationalizedCohomologyHodge_native_step (n p : ℤ) :
    ((H.rationalizedCohomologyHodge n).step p).map (H.cohomologyScalarEquiv n).toLinearMap =
      (H.native.bifiltered.cohomologyFiltration n).step p :=
  Submodule.map_comap_eq_of_surjective (H.cohomologyScalarEquiv n).surjective _

theorem cohomologyScalarEquiv_weight_exact (n a : ℤ) :
    (((H.rationalized.weighted.cohomologyWeight n).step a).baseChange ℂ).map
      (H.cohomologyScalarEquiv n).toLinearMap =
    (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a := by
  let e := BoundedWeightedCochain.scalarCohomologyTensorEquiv H.rationalized n
  have he : (((H.rationalized.weighted.cohomologyWeight n).step a).baseChange ℂ).map
      e.symm.toLinearMap =
    ((BoundedWeightedCochain.scalarComplex H.rationalized).weighted.cohomologyWeight n).step a := by
    rw [Submodule.map_equiv_eq_comap_symm]
    exact (BoundedWeightedCochain.scalarCohomology_weight_comap H.rationalized a n).symm
  change (((H.rationalized.weighted.cohomologyWeight n).step a).baseChange ℂ).map
    ((BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n).hom.comp
      e.symm.toLinearMap) = _
  rw [Submodule.map_comp,he]
  exact H.augmentedWeightedCohomology_weight_exact n a

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
