import CodexAIGCGenericWeightedAugmentationNaturality
import CodexAIGCComparisonMappedAppend

/-! Actual total weighted augmentation respects a genuine final native arrow.
This is an equality of actual Hn maps, with the original counit retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem augmentedWeightedCohomologyMap_postcompose
    {C : BoundedWeightedCochain K} {D D' : BoundedWeightedCochain ℂ}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (g : D ⟶ D') (hg : filteredQuasiIso ((restrictFunctor (algebraMap K ℂ)).map g))
    (n : ℤ) :
    augmentedWeightedCohomologyMap (b.postcompose ((restrictFunctor (algebraMap K ℂ)).map g) hg) n =
      augmentedWeightedCohomologyMap b n ≫ (weightedCohomologyFunctor n).map g := by
  have hc := congrArg ((weightedCohomologyFunctor n).map)
    (scalarWeightedCounit_naturality (K:=K) g)
  rw [Functor.map_comp,Functor.map_comp] at hc
  unfold augmentedWeightedCohomologyMap
  rw [PseudoMorphism.map_postcompose,PseudoMorphism.realize_postcompose_arrow]
  rw [Category.assoc,hc]
  exact (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain
