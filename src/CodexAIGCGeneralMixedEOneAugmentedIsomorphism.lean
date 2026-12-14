import CodexAIGCGeneralMixedEOneAugmentationCoherence
import CodexAIGCGeneralMixedEOneComparison
import CodexAIGCGenericEOneNativeFiltration

/-! Prepared, unverified E1 augmented isomorphism derived from the actual
MHC graded comparison. No total augmentation isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedEOneComparison_isIso (a n : ℤ) :
    IsIso (BoundedWeightedCochain.augmentedEOneComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n) := by
  letI := H.secondComparison_graded_iso a n
  have hc := WeightedSourceComparison.eOneAugmentation_coherence H.secondComparison a n
  have hi : IsIso (BoundedWeightedCochain.augmentedEOneComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n ≫
      (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom) := by
    rw [← hc]
    infer_instance
  letI := hi
  exact IsIso.of_isIso_comp_right _
    (H.native.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom

/-- Native E1 direct F is the actual GrW-HC cohomology filtration pulled
back by its canonical E1 isomorphism. No F matching hypothesis is added. -/
theorem nativeEOneDirectFiltration_eq (a n p : ℤ) :
    (H.native.bifiltered.pageDirectFiltration 1 a n).step p =
      (H.eOneNativeCohomologyFiltration a n).step p := by
  exact H.native.bifiltered.eOneDirectFiltration_eq_cohomologyComap a n p
end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
