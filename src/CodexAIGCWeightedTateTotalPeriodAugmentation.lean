import CodexAIGCWeightedShiftTotalAugmentation

/-! Prepared and unverified: full actual Tate augmentation carries the literal
period, including the original counit and all raw comparison tails. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]

theorem tateComparison_total_augmentation
    {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k n : ℤ) :
    augmentedWeightedCohomologyMap (tateComparison b k) n =
      augmentedWeightedCohomologyMap b n ≫
        HomologicalComplex.homologyMap (TatePeriodAction.complexIso D.weighted.complex k).hom n := by
  change augmentedWeightedCohomologyMap
    ((normalizedWeightShiftComparison (algebraMap K ℂ) b (2*k)).postcompose
      ((restrictFunctor (algebraMap K ℂ)).map (periodIso (D.weightReindex (2*k)) k).hom)
      (filteredQuasiIso_of_isIso _)) n = _
  rw [augmentedWeightedCohomologyMap_postcompose]
  change augmentedWeightedCohomologyMap
    (normalizedWeightShiftComparison (algebraMap K ℂ) b (2*k)) n ≫
      HomologicalComplex.homologyMap (TatePeriodAction.complexIso D.weighted.complex k).hom n = _
  rw [normalizedWeightShift_total_augmentation]

theorem tateComparison_total_augmentation_apply
    {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (k n : ℤ)
    (x : (scalarWeightedFunctor.obj C).weighted.complex.homology n) :
    (augmentedWeightedCohomologyMap (tateComparison b k) n).hom x =
      TateComplexLattice.period k • (augmentedWeightedCohomologyMap b n).hom x := by
  rw [tateComparison_total_augmentation]
  change (HomologicalComplex.homologyMap
    (TatePeriodAction.complexIso D.weighted.complex k).hom n).hom _ = _
  exact TatePeriodAction.cohomologyMap_apply D.weighted.complex k n _

end CodexAIGC.MixedHodge.BoundedWeightedCochain