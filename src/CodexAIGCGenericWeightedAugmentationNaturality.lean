import CodexAIGCGenericWeightedCounitNaturality
import CodexAIGCGenericAugmentedWeightedCohomology
import CodexAIGCComparisonNaturality
import CodexAIGCComparisonMappedHom

/-! Prepared: full raw weighted comparison diagrams induce actual augmentation squares. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C C' : BoundedWeightedCochain K} {D D' : BoundedWeightedCochain ℂ}
  {b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D)}
  {b' : PseudoMorphism (filteredQuasiIso (K:=K)) C' (restrict (algebraMap K ℂ) D')}

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem augmentedWeightedCohomologyMap_square
    (h : PseudoMorphism.Hom b b') (g : D ⟶ D')
    (hg : h.target = (restrictFunctor (algebraMap K ℂ)).map g) (n : ℤ) :
    (weightedCohomologyFunctor n).map (scalarWeightedFunctor.map h.source) ≫
      augmentedWeightedCohomologyMap b' n =
    augmentedWeightedCohomologyMap b n ≫ (weightedCohomologyFunctor n).map g := by
  let hm := h.map scalarWeightedFunctor (fun f hf => scalarWeightedMap_filteredQuasiIso f hf)
  have hs := hm.realize_square (weightedCohomologyFunctor n)
    (filteredQuasiIso_inverted_weightedCohomology n)
  dsimp only [hm,PseudoMorphism.Hom.map] at hs
  have hc := congrArg ((weightedCohomologyFunctor n).map)
    (scalarWeightedCounit_naturality (K:=K) g)
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp] at hc
  unfold augmentedWeightedCohomologyMap
  rw [← Category.assoc,hs,Category.assoc]
  change _ ≫ ((weightedCohomologyFunctor n).map (scalarWeightedFunctor.map h.target) ≫
    (weightedCohomologyFunctor n).map (scalarWeightedCounit D')) = _
  rw [hg,hc,← Category.assoc]

end CodexAIGC.MixedHodge.BoundedWeightedCochain