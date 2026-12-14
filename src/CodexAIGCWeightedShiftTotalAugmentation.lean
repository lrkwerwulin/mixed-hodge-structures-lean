import CodexAIGCWeightedShiftTotalScalarRealization
import CodexAIGCWeightedShiftGradedAugmentation

/-! Actual normalized weight reindexing leaves the full total augmentation
unchanged after forgetting W. This is proved from the genuine functor identity,
not assumed from a total cohomology isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]

theorem normalizedWeightShift_total_augmentation
    {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))
    (s n : ℤ) :
    augmentedWeightedCohomologyMap (normalizedWeightShiftComparison (algebraMap K ℂ) b s) n =
      augmentedWeightedCohomologyMap b n := by
  have hr := PseudoMorphism.realize_map scalarWeightedFunctor
    (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)
    (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)
    (totalScalarCohomologyFunctor_inverts (K:=K) n)
    (b.map (weightReindexFunctor s) (fun g hg => weightReindex_filteredQuasiIso g hg s))
  have hr0 := PseudoMorphism.realize_map scalarWeightedFunctor
    (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)
    (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)
    (totalScalarCohomologyFunctor_inverts (K:=K) n) b
  have hid : (totalScalarCohomologyFunctor (K:=K) n).map
      (weightShiftRestrictionIso (algebraMap K ℂ) D s).hom = 𝟙 _ := by
    change (totalScalarCohomologyFunctor (K:=K) n).map
      (𝟙 ((restrict (algebraMap K ℂ) D).weightReindex s)) = 𝟙 _
    exact (totalScalarCohomologyFunctor (K:=K) n).map_id _
  have hc : (weightedCohomologyFunctor n).map
      (scalarWeightedCounit (K:=K) (D.weightReindex s)) =
      (weightedCohomologyFunctor n).map (scalarWeightedCounit (K:=K) D) := rfl
  unfold normalizedWeightShiftComparison augmentedWeightedCohomologyMap
  rw [PseudoMorphism.map_postcompose,PseudoMorphism.realize_postcompose_arrow,hr]
  change ((b.map (weightReindexFunctor s)
    (fun g hg => weightReindex_filteredQuasiIso g hg s)).realize
      (totalScalarCohomologyFunctor n) (totalScalarCohomologyFunctor_inverts n) ≫
    (totalScalarCohomologyFunctor n).map (weightShiftRestrictionIso (algebraMap K ℂ) D s).hom) ≫ _ = _
  rw [weightReindex_totalScalar_realize]
  rw [hid]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((weightedCohomologyFunctor n).map (scalarWeightedCounit (K:=K) (D.weightReindex s))).hom
      ((b.realize (totalScalarCohomologyFunctor n) (totalScalarCohomologyFunctor_inverts n)).hom x) =
    ((weightedCohomologyFunctor n).map (scalarWeightedCounit (K:=K) D)).hom
      (((b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
        (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)).hom x)
  rw [hc]
  exact congrArg ((weightedCohomologyFunctor n).map (scalarWeightedCounit (K:=K) D)).hom
    (congrArg (fun q => q.hom x) hr0).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain
