import CodexAIGCNativeTateGradedStrictness
import CodexAIGCWeightedTateAugmentationIso
import CodexAIGCLiteralTateWeightedBasisHom
import CodexAIGCWeightedComparisonGradedHom

/-! Literal rational Tate tensor Grβ augmentation isomorphisms, derived from
actual old Grβ isomorphisms via the complete raw basis diagram. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.WeightedSourceComparison
open CategoryTheory Comparison BoundedWeightedCochain
variable {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]

theorem literalTate_graded_augmentation_isIso
    (C : BoundedWeightedCochain K) (D : BoundedNativeBifilteredCochain)
    (b : Comparison C D) (hf : (algebraMap K ℂ).Flat) (k a n : ℤ)
    (hold : IsIso ((graded C D b (a+2*k)).augmentedCohomologyMap hf n)) :
    IsIso ((graded (RationalTateTensor.bounded C k) (D.tateReindex k)
      (literalTateComparison b k) a).augmentedCohomologyMap hf n) := by
  have ho : IsIso ((unshiftedGradedComparison (algebraMap K ℂ) b (a+2*k)).augmentedCohomologyMap hf n) := hold
  letI := tateComparison_graded_augmentation_isIso b hf k a n ho
  let h := literalTateBasisHom b k
  have hs := gradedAugmentation_sameNative_square (D:=D.tateReindex k) h rfl hf a n
  haveI : IsIso h.source := by
    change IsIso ((RationalTateTensor.weightedBasisNatIso (K:=K) k).hom.app C)
    infer_instance
  let J := gradedFunctor (K:=K) a ⋙ BoundedCochain.cohomologyFunctor (ModuleCat K) n
  haveI : IsIso (HomologicalComplex.homologyMap ((gradedFunctor a).map h.source) n) :=
    inferInstanceAs (IsIso (J.map h.source))
  have hi : IsIso ((ModuleCat.extendScalars (algebraMap K ℂ)).map
      (HomologicalComplex.homologyMap ((gradedFunctor a).map h.source) n) ≫
      (graded (C.weightReindex (2*k)) (D.tateReindex k) (tateComparison b k) a).augmentedCohomologyMap hf n) :=
    inferInstanceAs (IsIso (_ ≫
      (unshiftedGradedComparison (algebraMap K ℂ) (tateComparison b k) a).augmentedCohomologyMap hf n))
  exact hs ▸ hi

end CodexAIGC.MixedHodge.WeightedSourceComparison
