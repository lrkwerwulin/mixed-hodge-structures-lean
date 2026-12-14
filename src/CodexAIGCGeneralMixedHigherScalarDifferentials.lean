import CodexAIGCGeneralMixedHigherScalarEquivalences
import CodexAIGCGenericSpectralAugmentationDifferentials
import CodexAIGCNativeScalarSquares

/-! Every actual positive-page scalar comparison commutes with both
outgoing and incoming differentials, derived from full κ/counit diagrams. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem positivePageScalarEquiv_differential (t : ℕ) (a n : ℤ) :
    (H.positivePageScalarEquiv t (a-((t+1:ℕ):ℤ)) (n+1)).toLinearMap.comp
      ((H.rationalized.weighted.spectralDifferential (t+1) a n).baseChange ℂ) =
    (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential (t+1) a n).comp
      (H.positivePageScalarEquiv t a n).toLinearMap := by
  exact NativeScalarExtension.tensorized_square
    (ModuleCat.ofHom (H.rationalized.weighted.spectralDifferential (t+1) a n))
    (ModuleCat.ofHom (H.native.bifiltered.toWeightedCochainComplex.spectralDifferential (t+1) a n))
    (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison t a n)
    (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)
      H.secondComparison t (a-((t+1:ℕ):ℤ)) (n+1))
    (BoundedWeightedCochain.augmentedSpectralPageComparison_differential
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison t a n)

theorem positivePageScalarEquiv_incoming (t : ℕ) (a n : ℤ) :
    (H.positivePageScalarEquiv t a n).toLinearMap.comp
      ((H.rationalized.weighted.spectralIncoming (t+1) a n).baseChange ℂ) =
    (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming (t+1) a n).comp
      (H.positivePageScalarEquiv t (a+((t+1:ℕ):ℤ)) (n-1)).toLinearMap := by
  exact NativeScalarExtension.tensorized_square
    (ModuleCat.ofHom (H.rationalized.weighted.spectralIncoming (t+1) a n))
    (ModuleCat.ofHom (H.native.bifiltered.toWeightedCochainComplex.spectralIncoming (t+1) a n))
    (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ)
      H.secondComparison t (a+((t+1:ℕ):ℤ)) (n-1))
    (BoundedWeightedCochain.augmentedSpectralPageComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison t a n)
    (BoundedWeightedCochain.augmentedSpectralPageComparison_incoming
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison t a n)

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
