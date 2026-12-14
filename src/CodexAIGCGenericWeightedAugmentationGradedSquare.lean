import CodexAIGCGenericGradedCohomologyCounitSquare
import CodexAIGCGenericScalarComparisonGradedCohomology
import CodexAIGCGeneralMixedGradedCohomologyAugmentation

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain ℂ}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict (algebraMap K ℂ) D))

def scalarAugmentedGradedCohomologyMap (a n : ℤ) :
    ModuleCat.of ℂ (((scalarComplex C).weighted.cohomologyWeight n).Graded a) ⟶
      ModuleCat.of ℂ ((D.weighted.cohomologyWeight n).Graded a) :=
  (b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
      (cohomologyWeightGradedFunctor a n) (filteredQuasiIso_inverted_cohomologyWeightGraded a n) ≫
    (cohomologyWeightGradedFunctor a n).map (scalarWeightedCounit (K:=K) D)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem scalarAugmentedGradedCohomology_square (a n : ℤ) :
    (scalarCohomologyGradedNativeEquiv C a n).toModuleIso.hom ≫
      augmentedCohomologyWeightGradedComparison (algebraMap K ℂ) b a n =
    scalarAugmentedGradedCohomologyMap b a n := by
  let e := (scalarCohomologyGradedNativeEquiv C a n).toModuleIso.hom
  let eR := (scalarCohomologyGradedNativeEquiv (restrict (algebraMap K ℂ) D) a n).toModuleIso.hom
  let E := ModuleCat.extendScalars (algebraMap K ℂ)
  let k := b.realize (cohomologyWeightGradedFunctor a n)
    (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
  let kC := (b.map scalarWeightedFunctor (fun g hg => scalarWeightedMap_filteredQuasiIso g hg)).realize
    (cohomologyWeightGradedFunctor a n) (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
  let r := restrictedCohomologyWeightGradedHom (algebraMap K ℂ) D a n
  let ε := (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app
    (ModuleCat.of ℂ ((D.weighted.cohomologyWeight n).Graded a))
  have hk : e ≫ E.map k = kC ≫ eR := scalarComparison_gradedCohomology_square b a n
  have hc : eR ≫ E.map r ≫ ε = (cohomologyWeightGradedFunctor a n).map
      (scalarWeightedCounit (K:=K) D) := scalarWeightedCounit_gradedCohomology_square D a n
  change e ≫ (E.map (k ≫ r) ≫ ε) = kC ≫ _
  rw [CategoryTheory.Functor.map_comp,← Category.assoc,← Category.assoc,hk]
  simpa only [Category.assoc] using congrArg (fun m => kC ≫ m) hc

end CodexAIGC.MixedHodge.BoundedWeightedCochain

namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem scalarAugmentedGradedCohomologyMap_isIso (a n : ℤ) :
    IsIso (BoundedWeightedCochain.scalarAugmentedGradedCohomologyMap H.secondComparison a n) := by
  have hs := BoundedWeightedCochain.scalarAugmentedGradedCohomology_square H.secondComparison a n
  letI := H.augmentedCohomologyWeightGradedComparison_isIso a n
  rw [← hs]
  infer_instance

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex