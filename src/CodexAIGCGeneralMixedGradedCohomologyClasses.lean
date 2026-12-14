import CodexAIGCGeneralMixedGradedCohomologyScalarEquiv
import CodexAIGCGeneralMixedCohomologyFiltrations
import CodexAIGCGenericScalarCohomologyGenerators

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def nativeCohomologyWeightLift (a n : ℤ) (z : ℂ)
    (x : (H.rationalized.weighted.cohomologyWeight n).step a) :
    (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).step a :=
  ⟨(BoundedWeightedCochain.augmentedWeightedCohomologyMap H.secondComparison n)
    (BoundedWeightedCochain.scalarCohomologyWeightLift H.rationalized a n z x).val,
    BoundedWeightedCochain.augmentedWeightedCohomology_preserves H.secondComparison n a
      ⟨_,(BoundedWeightedCochain.scalarCohomologyWeightLift H.rationalized a n z x).property,rfl⟩⟩

theorem nativeCohomologyWeightLift_value (a n : ℤ) (z : ℂ)
    (x : (H.rationalized.weighted.cohomologyWeight n).step a) :
    (H.nativeCohomologyWeightLift a n z x).val =
      H.cohomologyScalarEquiv n (z ⊗ₜ[CanonicalRationalization.Carrier R] x.val) := rfl

theorem gradedCohomologyScalarEquiv_class (a n : ℤ) (z : ℂ)
    (x : (H.rationalized.weighted.cohomologyWeight n).step a) :
    H.gradedCohomologyScalarEquiv a n
      (z ⊗ₜ[CanonicalRationalization.Carrier R] gradedClass _ _ x) =
      gradedClass _ _ (H.nativeCohomologyWeightLift a n z x) := by
  let u := BoundedWeightedCochain.scalarCohomologyWeightLift H.rationalized a n z x
  have hs := congrArg (fun m => m (gradedClass _ _ u))
    (BoundedWeightedCochain.scalarAugmentedGradedCohomology_square H.secondComparison a n)
  change H.gradedCohomologyScalarEquiv a n
    (BoundedWeightedCochain.scalarCohomologyGradedEquiv H.rationalized a n (gradedClass _ _ u)) =
    (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap H.secondComparison a n)
      (gradedClass _ _ u) at hs
  rw [BoundedWeightedCochain.scalarCohomologyGradedEquiv_weightLift] at hs
  have hh := LinearMap.congr_fun
    (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap_hom H.secondComparison a n)
    (gradedClass _ _ u)
  exact hs.trans hh

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
