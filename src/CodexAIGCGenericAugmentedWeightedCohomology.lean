import CodexAIGCGenericComparisonCohomologyWeights
import CodexAIGCGenericWeightedScalarCounit
import CodexAIGCComparisonMappedRealization

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))

def augmentedWeightedCohomologyMap (n : ℤ) :
    (scalarComplex C).weighted.complex.homology n ⟶ D.weighted.complex.homology n :=
  (b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
      (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n) ≫
    (weightedCohomologyFunctor n).map (scalarWeightedCounit D)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem augmentedWeightedCohomology_preserves (n a : ℤ) :
    (((scalarComplex C).weighted.cohomologyWeight n).step a).map
      (augmentedWeightedCohomologyMap b n).hom ≤ (D.weighted.cohomologyWeight n).step a := by
  have hb := pseudo_weightedCohomology_preserves
    (b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)) n a
  have hc : (((scalarComplex (restrict (algebraMap K ℂ) D)).weighted.cohomologyWeight n).step a).map
      ((weightedCohomologyFunctor n).map (scalarWeightedCounit D)).hom ≤
        (D.weighted.cohomologyWeight n).step a := by
    rw [weightedCohomologyFunctor_map]
    exact (scalarWeightedCounit D).cohomologyLinear_preserves_weight n a
  change (((scalarComplex C).weighted.cohomologyWeight n).step a).map
    (((weightedCohomologyFunctor n).map (scalarWeightedCounit D)).hom.comp
      ((b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
        (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)).hom) ≤ _
  rw [Submodule.map_comp]
  exact (Submodule.map_mono hb).trans hc

end CodexAIGC.MixedHodge.BoundedWeightedCochain