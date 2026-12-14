import CodexAIGCComparisonNestedRealization
import CodexAIGCWeightedTateComparison

/-! Prepared: the actual shift-then-grade comparison has the same augmentation
as the full graded natural-transformation diagram. Raw tails are retained;
only their canonical realizations are identified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)
variable {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}

def normalizedWeightShiftComparison
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (s : ℤ) :
    PseudoMorphism (filteredQuasiIso (K:=K)) (C.weightReindex s)
      (restrict f (D.weightReindex s)) :=
  (b.map (weightReindexFunctor s)
    (fun g hg => weightReindex_filteredQuasiIso g hg s)).postcompose
      (weightShiftRestrictionIso f D s).hom (filteredQuasiIso_of_isIso _)

theorem normalizedWeightShift_graded_realize_eq
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D)) (s a : ℤ)
    {E : Type*} [Category E] (F : BoundedCochain (ModuleCat K) ⥤ E)
    (hF : (BoundedCochain.quasiIso (ModuleCat K)).IsInvertedBy F) :
    (unshiftedGradedComparison f (normalizedWeightShiftComparison f b s) a).realize F hF =
      (shiftedGradedComparison f b s a).realize F hF := by
  unfold unshiftedGradedComparison normalizedWeightShiftComparison shiftedGradedComparison
  rw [PseudoMorphism.map_postcompose]
  simp only [PseudoMorphism.realize_postcompose_arrow]
  rw [PseudoMorphism.realize_nested_map (weightReindexFunctor s) (gradedFunctor a)
    (fun g hg => weightReindex_filteredQuasiIso g hg s) (fun _g hg => hg a) F hF]
  simp only [shiftedGradedEndpoint, Functor.map_comp, Category.assoc]

theorem normalizedWeightShift_graded_augmentation_eq
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))
    (hf : f.Flat) (s a n : ℤ) :
    (unshiftedGradedComparison f (normalizedWeightShiftComparison f b s) a).augmentedCohomologyMap hf n =
      (shiftedGradedComparison f b s a).augmentedCohomologyMap hf n := by
  rw [SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_eq_realize,
    SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_eq_realize,
    normalizedWeightShift_graded_realize_eq]

end CodexAIGC.MixedHodge.BoundedWeightedCochain
