import CodexAIGCWeightedAugmentationPostcompose
import CodexAIGCWeightedTatePeriodGraded

/-! Actual Tate period augmentation and graded invertibility, derived from
old graded augmentation and canonical dictionaries, not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]
variable {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}

theorem tateComparison_graded_augmentation_period
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (hf : (algebraMap K ℂ).Flat) (k a n : ℤ) :
    (unshiftedGradedComparison (algebraMap K ℂ) (tateComparison b k) a).augmentedCohomologyMap hf n =
      (unshiftedGradedComparison (algebraMap K ℂ)
        (normalizedWeightShiftComparison (algebraMap K ℂ) b (2*k)) a).augmentedCohomologyMap hf n ≫
      HomologicalComplex.homologyMap
        ((gradedFunctor a).map (periodIso (D.weightReindex (2*k)) k).hom) n := by
  simpa only [tateComparison, normalizedWeightShiftComparison, tatePeriodArrow,
    tateReindexTargetIso, weightShiftRestrictionIso] using
    unshiftedGradedAugmentation_postcompose (algebraMap K ℂ)
      (normalizedWeightShiftComparison (algebraMap K ℂ) b (2*k))
      (periodIso (D.weightReindex (2*k)) k).hom
      (filteredQuasiIso_of_isIso _) hf a n

theorem normalizedWeightShift_graded_augmentation_isIso
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (hf : (algebraMap K ℂ).Flat) (s a n : ℤ)
    (h : IsIso ((unshiftedGradedComparison (algebraMap K ℂ) b (a+s)).augmentedCohomologyMap hf n)) :
    IsIso ((unshiftedGradedComparison (algebraMap K ℂ)
      (normalizedWeightShiftComparison (algebraMap K ℂ) b s) a).augmentedCohomologyMap hf n) := by
  letI := h
  have hs := shiftedGradedAugmentation_basis_square (algebraMap K ℂ) b hf s a n
  rw [← normalizedWeightShift_graded_augmentation_eq] at hs
  haveI : IsIso (HomologicalComplex.homologyMap (weightReindexGradedBoundedIso C s a).hom n) :=
    inferInstanceAs (IsIso ((BoundedCochain.cohomologyFunctor (ModuleCat K) n).map
      (weightReindexGradedBoundedIso C s a).hom))
  haveI : IsIso (HomologicalComplex.homologyMap (weightReindexGradedBoundedIso D s a).hom n) :=
    inferInstanceAs (IsIso ((BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n).map
      (weightReindexGradedBoundedIso D s a).hom))
  have hi : IsIso ((ModuleCat.extendScalars (algebraMap K ℂ)).map
      (HomologicalComplex.homologyMap (weightReindexGradedBoundedIso C s a).hom n) ≫
      (unshiftedGradedComparison (algebraMap K ℂ) b (a+s)).augmentedCohomologyMap hf n) := inferInstance
  rw [hs] at hi
  letI := hi
  exact IsIso.of_isIso_comp_right
    ((unshiftedGradedComparison (algebraMap K ℂ)
      (normalizedWeightShiftComparison (algebraMap K ℂ) b s) a).augmentedCohomologyMap hf n)
    (HomologicalComplex.homologyMap (weightReindexGradedBoundedIso D s a).hom n)

theorem tateComparison_graded_augmentation_isIso
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (hf : (algebraMap K ℂ).Flat) (k a n : ℤ)
    (h : IsIso ((unshiftedGradedComparison (algebraMap K ℂ) b (a+2*k)).augmentedCohomologyMap hf n)) :
    IsIso ((unshiftedGradedComparison (algebraMap K ℂ) (tateComparison b k) a).augmentedCohomologyMap hf n) := by
  rw [tateComparison_graded_augmentation_period]
  letI := normalizedWeightShift_graded_augmentation_isIso b hf (2*k) a n h
  let J := gradedFunctor (K:=ℂ) a ⋙ BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n
  exact inferInstanceAs (IsIso (_ ≫ J.map (periodIso (D.weightReindex (2*k)) k).hom))

end CodexAIGC.MixedHodge.BoundedWeightedCochain
