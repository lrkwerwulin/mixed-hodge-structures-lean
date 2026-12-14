import CodexAIGCGenericWeightedAugmentationGradedSquare
import CodexAIGCGenericComparisonCohomologyClasses
import CodexAIGCGenericAugmentedWeightedCohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))

def augmentedWeightedCohomologyGradedLinear (a n : ℤ) :
    ((scalarComplex C).weighted.cohomologyWeight n).Graded a →ₗ[ℂ]
      (D.weighted.cohomologyWeight n).Graded a :=
  filteredGradedMap ((scalarComplex C).weighted.cohomologyWeight n) (D.weighted.cohomologyWeight n)
    (augmentedWeightedCohomologyMap b n).hom (fun j => augmentedWeightedCohomology_preserves b n j) a

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarAugmentedGradedCohomologyMap_hom (a n : ℤ) :
    (scalarAugmentedGradedCohomologyMap b a n).hom = augmentedWeightedCohomologyGradedLinear b a n := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,rfl⟩ := (((scalarComplex C).weighted.cohomologyWeight n).gradedDenominator a).mkQ_surjective x
  let bC := b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)
  let v := bC.realize (cohomologyWeightNumeratorFunctor a n)
    (filteredQuasiIso_inverted_cohomologyWeightNumerator a n) u
  let k := bC.realize (weightedCohomologyFunctor n) (filteredQuasiIso_inverted_weightedCohomology n)
  have hκ := comparisonCohomology_graded_class bC a n u
  have hv : v.val = k u.val := comparisonCohomology_numerator_value bC a n u
  have hc := congrArg ModuleCat.Hom.hom
    (cohomologyWeightGradedFunctor_map (scalarWeightedCounit (K:=K) D) a n)
  have hleft := (congrArg (fun y =>
      (cohomologyWeightGradedFunctor a n).map (scalarWeightedCounit (K:=K) D) y) hκ).trans
    (congrArg (fun f : ((scalarComplex (restrict (algebraMap K ℂ) D)).weighted.cohomologyWeight n).Graded a →ₗ[ℂ]
      (D.weighted.cohomologyWeight n).Graded a => f (gradedClass _ _ v)) hc)
  have hh := congrArg ModuleCat.Hom.hom (weightedCohomologyFunctor_map (scalarWeightedCounit (K:=K) D) n)
  have hval : (scalarWeightedCounit (K:=K) D).cohomologyLinear n v.val =
      (augmentedWeightedCohomologyMap b n).hom u.val :=
    (congrArg ((scalarWeightedCounit (K:=K) D).cohomologyLinear n) hv).trans
      (congrArg (fun f : (scalarComplex (restrict (algebraMap K ℂ) D)).weighted.complex.homology n →ₗ[ℂ]
        D.weighted.complex.homology n => f (k u.val)) hh).symm
  have hquot : (scalarWeightedCounit (K:=K) D).cohomologyGradedMap a n (gradedClass _ _ v) =
      augmentedWeightedCohomologyGradedLinear b a n (gradedClass _ _ u) := by
    change gradedClass ((D.weighted.cohomologyWeight n).step a)
      ((D.weighted.cohomologyWeight n).step (a-1)) ⟨_,_⟩ =
      gradedClass ((D.weighted.cohomologyWeight n).step a)
        ((D.weighted.cohomologyWeight n).step (a-1)) ⟨_,_⟩
    congr 1
    exact Subtype.ext hval
  exact hleft.trans hquot

end CodexAIGC.MixedHodge.BoundedWeightedCochain