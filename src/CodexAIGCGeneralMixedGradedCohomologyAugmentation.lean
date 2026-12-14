import CodexAIGCGenericCohomologyWeightRestriction
import CodexAIGCGeneralMixedStableAugmentationIso
import CodexAIGCComparisonFunctorTransport

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
  {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
  (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))

def augmentedCohomologyWeightGradedComparison (a n : ℤ) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of K ((C.weighted.cohomologyWeight n).Graded a)) ⟶
      ModuleCat.of S ((D.weighted.cohomologyWeight n).Graded a) :=
  (ModuleCat.extendScalars f).map
    (b.realize (cohomologyWeightGradedFunctor a n)
      (filteredQuasiIso_inverted_cohomologyWeightGraded a n) ≫
        restrictedCohomologyWeightGradedHom f D a n) ≫
      (ModuleCat.extendRestrictScalarsAdj f).counit.app _

theorem augmentedStableCohomology_square (a n : ℤ) :
    (ModuleCat.extendScalars f).map (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
      augmentedCohomologyWeightGradedComparison f b a n =
    augmentedStablePageComparison f b a n ≫ (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom := by
  let cC := (C.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom
  let cD := (D.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom
  have hn := b.realize_naturality (stableCohomologyWeightNatIso a n).hom
    (filteredQuasiIso_inverted_stablePage a n)
    (filteredQuasiIso_inverted_cohomologyWeightGraded a n)
  change cC ≫ b.realize (cohomologyWeightGradedFunctor a n)
    (filteredQuasiIso_inverted_cohomologyWeightGraded a n) =
    b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) ≫
      ((restrict f D).weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom at hn
  have hraw : cC ≫
      (b.realize (cohomologyWeightGradedFunctor a n)
        (filteredQuasiIso_inverted_cohomologyWeightGraded a n) ≫
          restrictedCohomologyWeightGradedHom f D a n) =
    (b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) ≫
      restrictedStablePageHom f D a n) ≫ (ModuleCat.restrictScalars f).map cD := by
    rw [← Category.assoc,hn,Category.assoc,restrictedStableCohomology_square]
    exact (Category.assoc _ _ _).symm
  change (ModuleCat.extendScalars f).map cC ≫ ((ModuleCat.extendScalars f).map _ ≫ _) =
    ((ModuleCat.extendScalars f).map _ ≫ _) ≫ cD
  rw [← Category.assoc,← CategoryTheory.Functor.map_comp,hraw,CategoryTheory.Functor.map_comp,Category.assoc]
  have hc := (ModuleCat.extendRestrictScalarsAdj f).counit.naturality cD
  change (ModuleCat.extendScalars f).map ((ModuleCat.restrictScalars f).map cD) ≫
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (ModuleCat.of S ((D.weighted.cohomologyWeight n).Graded a)) =
    (ModuleCat.extendRestrictScalarsAdj f).counit.app (ModuleCat.of S (D.weighted.StablePage a n)) ≫ cD at hc
  exact (congrArg (fun k => (ModuleCat.extendScalars f).map
    (b.realize (stablePageFunctor a n) (filteredQuasiIso_inverted_stablePage a n) ≫
      restrictedStablePageHom f D a n) ≫ k) hc).trans (Category.assoc _ _ _).symm

end CodexAIGC.MixedHodge.BoundedWeightedCochain

namespace CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex
open CategoryTheory
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  (H : GeneralCoefficientMixedHodgeComplex R)

theorem augmentedCohomologyWeightGradedComparison_isIso (a n : ℤ) :
    IsIso (BoundedWeightedCochain.augmentedCohomologyWeightGradedComparison
      (algebraMap (CanonicalRationalization.Carrier R) ℂ) H.secondComparison a n) := by
  let f := algebraMap (CanonicalRationalization.Carrier R) ℂ
  letI := H.augmentedStableComparison_isIso a n
  have hs := BoundedWeightedCochain.augmentedStableCohomology_square f H.secondComparison a n
  have hi : IsIso ((ModuleCat.extendScalars f).map
      (H.rationalized.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom ≫
        BoundedWeightedCochain.augmentedCohomologyWeightGradedComparison f H.secondComparison a n) := by
    rw [hs]
    infer_instance
  letI := hi
  exact IsIso.of_isIso_comp_left ((ModuleCat.extendScalars f).map
    (H.rationalized.weighted.stablePageGradedHomologyEquiv a n).toModuleIso.hom) _

end CodexAIGC.MixedHodge.GeneralCoefficientMixedHodgeComplex