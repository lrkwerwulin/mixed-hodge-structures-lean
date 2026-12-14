import CodexAIGCWeightedComparisonGradedHom
import CodexAIGCComparisonMappedAppend

/-! Prepared, unverified: expose the actual Gr-beta augmentation as its
raw weighted kappa realization, the genuine quotient/restriction endpoint
map, and the extension/restriction counit. No augmentation iso is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedSourceComparison
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]

def gradedAugmentationFunctor (a n : ℤ) : BoundedWeightedCochain K ⥤ ModuleCat ℂ :=
  BoundedWeightedCochain.gradedFunctor a ⋙
    extendBoundedCochain (algebraMap K ℂ) ⋙ BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n

theorem gradedAugmentationFunctor_inverts (hf : (algebraMap K ℂ).Flat) (a n : ℤ) :
    (BoundedWeightedCochain.filteredQuasiIso (K:=K)).IsInvertedBy
      (gradedAugmentationFunctor (K:=K) a n) := by
  intro C C' g hg
  exact BoundedCochain.quasiIso_inverted_cohomology (ModuleCat ℂ) n
    ((extendBoundedCochain (algebraMap K ℂ)).map
      ((BoundedWeightedCochain.gradedFunctor a).map g))
    (extendBoundedCochain_quasiIso (algebraMap K ℂ) hf _ (hg a))

theorem gradedAugmentation_map_eq_raw
    (C : BoundedWeightedCochain K) (D : BoundedNativeBifilteredCochain)
    (b : Comparison C D) (hf : (algebraMap K ℂ).Flat) (a n : ℤ) :
    letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
    (graded C D b a).augmentedCohomologyMap hf n =
      (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap K ℂ))
        (C.graded a).complex n).inv ≫
      b.realize (gradedAugmentationFunctor (K:=K) a n)
        (gradedAugmentationFunctor_inverts hf a n) ≫
      HomologicalComplex.homologyMap
        ((extendBoundedCochain (algebraMap K ℂ)).map
          (BoundedWeightedCochain.restrictedGradedComplexIso
            (algebraMap K ℂ) D.toWeighted a).hom) n ≫
      HomologicalComplex.homologyMap (coefficientCounit (algebraMap K ℂ)
        (D.nativeGraded a).toBounded) n := by
  letI := extendScalars_preservesHomology (algebraMap K ℂ) hf
  let G := extendBoundedCochain (algebraMap K ℂ) ⋙
    BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n
  let hG : (BoundedCochain.quasiIso (ModuleCat K)).IsInvertedBy G := by
    intro X Y g hg
    exact BoundedCochain.quasiIso_inverted_cohomology (ModuleCat ℂ) n
      ((extendBoundedCochain (algebraMap K ℂ)).map g)
      (extendBoundedCochain_quasiIso (algebraMap K ℂ) hf g hg)
  let p := b.map (V:=BoundedCochain.quasiIso (ModuleCat K))
    (BoundedWeightedCochain.gradedFunctor a) (fun g hg => hg a)
  have hr := PseudoMorphism.realize_map (BoundedWeightedCochain.gradedFunctor a)
    (fun g hg => hg a) G hG (gradedAugmentationFunctor_inverts hf a n) b
  have hp := PseudoMorphism.realize_map (extendBoundedCochain (algebraMap K ℂ))
    (extendBoundedCochain_quasiIso (algebraMap K ℂ) hf)
    (BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat ℂ) n) hG p
  unfold SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap graded
  change _ ≫ ((p.postcompose _ _).map (extendBoundedCochain (algebraMap K ℂ))
    (extendBoundedCochain_quasiIso (algebraMap K ℂ) hf)).realize
      (BoundedCochain.cohomologyFunctor (ModuleCat ℂ) n)
      (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat ℂ) n) ≫ _ = _
  rw [PseudoMorphism.map_postcompose,PseudoMorphism.realize_postcompose_arrow,hp,hr]
  simp only [Category.assoc]
  rfl

end CodexAIGC.MixedHodge.WeightedSourceComparison