import CodexAIGCWeightedShiftGradedAugmentation

/-! Actual graded augmentation dictionary for arbitrary flat field coefficients.
The full raw weighted diagram is realized before the true quotient endpoint
and counit; neither is supplied as a compatibility assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)

def weightedAugmentationFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat S :=
  gradedFunctor a ⋙ SourceLinearCoefficientPseudoMorphism.augmentedRealizationFunctor f n

theorem weightedAugmentationFunctor_inverts (hf : f.Flat) (a n : ℤ) :
    (filteredQuasiIso (K:=K)).IsInvertedBy (weightedAugmentationFunctor f a n) := by
  intro C D g hg
  exact SourceLinearCoefficientPseudoMorphism.augmentedRealizationFunctor_inverts f hf n
    ((gradedFunctor a).map g) (hg a)

theorem unshiftedGradedAugmentation_formula
    {C : BoundedWeightedCochain K} {D : BoundedWeightedCochain S}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))
    (hf : f.Flat) (a n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    (unshiftedGradedComparison f b a).augmentedCohomologyMap hf n =
      (mappedCohomologyIso (ModuleCat.extendScalars f) (C.graded a).complex n).inv ≫
      b.realize (weightedAugmentationFunctor f a n)
        (weightedAugmentationFunctor_inverts f hf a n) ≫
      (SourceLinearCoefficientPseudoMorphism.augmentedRealizationFunctor f n).map
        (restrictedGradedBoundedIso f D a).hom ≫
      HomologicalComplex.homologyMap (coefficientCounit f (D.graded a)) n := by
  letI := extendScalars_preservesHomology f hf
  rw [SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_eq_realize]
  unfold unshiftedGradedComparison
  rw [PseudoMorphism.realize_postcompose_arrow]
  rw [PseudoMorphism.realize_map (gradedFunctor a) (fun _g hg => hg a)
    (SourceLinearCoefficientPseudoMorphism.augmentedRealizationFunctor f n)
    (SourceLinearCoefficientPseudoMorphism.augmentedRealizationFunctor_inverts f hf n)
    (weightedAugmentationFunctor_inverts f hf a n)]
  simp only [Category.assoc]
  rfl

end CodexAIGC.MixedHodge.BoundedWeightedCochain
