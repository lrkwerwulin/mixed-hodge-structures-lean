import CodexAIGCWeightedAugmentationFormula
import CodexAIGCCoefficientCounitNaturality

/-! Graded augmentation respects a genuine final native weighted arrow.
The graded restriction square and counit naturality are both proved upstream. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace CodexAIGC.MixedHodge.BoundedWeightedCochain
open CategoryTheory Comparison
variable {K S : Type} [Field K] [Field S] (f : K →+* S)

theorem unshiftedGradedAugmentation_postcompose
    {C : BoundedWeightedCochain K} {D D' : BoundedWeightedCochain S}
    (b : PseudoMorphism (filteredQuasiIso (K:=K)) C (restrict f D))
    (g : D ⟶ D') (hg : filteredQuasiIso ((restrictFunctor f).map g))
    (hf : f.Flat) (a n : ℤ) :
    (unshiftedGradedComparison f (b.postcompose ((restrictFunctor f).map g) hg) a).augmentedCohomologyMap hf n =
      (unshiftedGradedComparison f b a).augmentedCohomologyMap hf n ≫
        HomologicalComplex.homologyMap ((gradedFunctor a).map g) n := by
  letI := extendScalars_preservesHomology f hf
  let L := extendBoundedCochain f
  let H := BoundedCochain.cohomologyFunctor (ModuleCat S) n
  have he := restrictedGradedBoundedIso_naturality f g a
  change ((gradedFunctor a).map ((restrictFunctor f).map g)) ≫
    (restrictedGradedBoundedIso f D' a).hom =
    (restrictedGradedBoundedIso f D a).hom ≫
      (restrictBoundedCochain f).map ((gradedFunctor a).map g) at he
  have hc := coefficientCounit_naturality f ((gradedFunctor a).map g)
  have hs :
      L.map ((gradedFunctor a).map ((restrictFunctor f).map g)) ≫
        L.map (restrictedGradedBoundedIso f D' a).hom ≫ coefficientCounit f (D'.graded a) =
      L.map (restrictedGradedBoundedIso f D a).hom ≫ coefficientCounit f (D.graded a) ≫
        (gradedFunctor a).map g := by
    have hL : L.map ((gradedFunctor a).map ((restrictFunctor f).map g)) ≫
        L.map (restrictedGradedBoundedIso f D' a).hom =
        L.map (restrictedGradedBoundedIso f D a).hom ≫
          L.map ((restrictBoundedCochain f).map ((gradedFunctor a).map g)) := by
      simpa only [Functor.map_comp] using congrArg (fun q => L.map q) he
    calc
      _ = (L.map ((gradedFunctor a).map ((restrictFunctor f).map g)) ≫
          L.map (restrictedGradedBoundedIso f D' a).hom) ≫ coefficientCounit f (D'.graded a) :=
        (Category.assoc _ _ _).symm
      _ = (L.map (restrictedGradedBoundedIso f D a).hom ≫
          L.map ((restrictBoundedCochain f).map ((gradedFunctor a).map g))) ≫
          coefficientCounit f (D'.graded a) := congrArg (fun q => q ≫ _) hL
      _ = L.map (restrictedGradedBoundedIso f D a).hom ≫
          (L.map ((restrictBoundedCochain f).map ((gradedFunctor a).map g)) ≫
            coefficientCounit f (D'.graded a)) := Category.assoc _ _ _
      _ = _ := congrArg (fun q => L.map (restrictedGradedBoundedIso f D a).hom ≫ q) hc

  have hH := congrArg (fun q => H.map q) hs
  simp only [Functor.map_comp] at hH
  rw [unshiftedGradedAugmentation_formula, unshiftedGradedAugmentation_formula]
  rw [PseudoMorphism.realize_postcompose_arrow]
  let pref := (mappedCohomologyIso (ModuleCat.extendScalars f) (C.graded a).complex n).inv ≫
    b.realize (weightedAugmentationFunctor f a n) (weightedAugmentationFunctor_inverts f hf a n)
  change pref ≫ H.map (L.map ((gradedFunctor a).map ((restrictFunctor f).map g))) ≫
      H.map (L.map (restrictedGradedBoundedIso f D' a).hom) ≫ H.map (coefficientCounit f (D'.graded a)) =
    pref ≫ H.map (L.map (restrictedGradedBoundedIso f D a).hom) ≫
      H.map (coefficientCounit f (D.graded a)) ≫ H.map ((gradedFunctor a).map g)
  simpa only [Category.assoc] using congrArg (fun q => pref ≫ q) hH

end CodexAIGC.MixedHodge.BoundedWeightedCochain
