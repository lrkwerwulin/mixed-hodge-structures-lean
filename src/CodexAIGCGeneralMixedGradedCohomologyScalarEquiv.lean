import CodexAIGCGenericAugmentedPageCohomologySquare
import CodexAIGCGeneralMixedHigherScalarEquivalences

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

def gradedCohomologyScalarEquiv (a n : ℤ) :
    ℂ ⊗[CanonicalRationalization.Carrier R]
      ((H.rationalized.weighted.cohomologyWeight n).Graded a) ≃ₗ[ℂ]
      (H.native.bifiltered.toWeightedCochainComplex.cohomologyWeight n).Graded a := by
  letI := H.augmentedCohomologyWeightGradedComparison_isIso a n
  exact (NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of (CanonicalRationalization.Carrier R)
      ((H.rationalized.weighted.cohomologyWeight n).Graded a))).symm.trans
    (asIso (BoundedWeightedCochain.augmentedCohomologyWeightGradedComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n)).toLinearEquiv

theorem gradedCohomology_scalar_page_square (t : ℕ) (a n : ℤ)
    (hC : BoundedWeightedCochain.StableAt (t+1) a n H.rationalized)
    (hTail : H.secondComparison.tail.AllObjects (BoundedWeightedCochain.StableAt (t+1) a n))
    (hD : BoundedWeightedCochain.StableAt (t+1) a n H.native.toWeighted) :
    (H.gradedCohomologyScalarEquiv a n).toLinearMap.comp
      ((H.rationalized.weighted.pageGradedHomologyEquiv (t+1) a n hC.1 hC.2).baseChange
        (CanonicalRationalization.Carrier R) ℂ).toLinearMap =
    (H.native.bifiltered.toWeightedCochainComplex.pageGradedHomologyEquiv
      (t+1) a n hD.1 hD.2).toLinearMap.comp (H.positivePageScalarEquiv t a n).toLinearMap := by
  let K := CanonicalRationalization.Carrier R
  let TP := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of K (H.rationalized.weighted.SpectralPage (t+1) a n))
  let TG := NativeScalarExtension.tensorEquiv (S:=ℂ)
    (ModuleCat.of K ((H.rationalized.weighted.cohomologyWeight n).Graded a))
  let c := (H.rationalized.weighted.pageGradedHomologyEquiv (t+1) a n hC.1 hC.2).toModuleIso.hom
  have hs := BoundedWeightedCochain.augmentedPage_cohomology_square
    (algebraMap K ℂ) H.secondComparison t a n hC hTail hD
  apply LinearMap.ext
  intro x
  have hx : (ModuleCat.extendScalars (algebraMap K ℂ)).map c (TP.symm x) =
      TG.symm (c.hom.baseChange ℂ x) := by
    apply TG.injective
    exact (NativeScalarExtension.tensorEquiv_naturality c (TP.symm x)).trans
      (by rw [TP.apply_symm_apply,TG.apply_symm_apply])
  have hv := congrArg (fun m => m (TP.symm x)) hs
  change (BoundedWeightedCochain.augmentedCohomologyWeightGradedComparison
      (algebraMap K ℂ) H.secondComparison a n)
      ((ModuleCat.extendScalars (algebraMap K ℂ)).map c (TP.symm x)) = _ at hv
  rw [hx] at hv
  exact hv

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
