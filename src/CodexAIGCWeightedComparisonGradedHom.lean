import CodexAIGCComparisonAppendHom
import CodexAIGCNativeWeightedComparison
import CodexAIGCCoefficientAugmentedNaturality

/-! Prepared, unverified: a raw weighted diagram with identical native
endpoint induces the actual graded source-linear diagram and augmented Hn
square, with the genuine quotient/restriction dictionary appended. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedSourceComparison
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ]
  {C C' : BoundedWeightedCochain K} {D : BoundedNativeBifilteredCochain}
  {b : Comparison C D} {b' : Comparison C' D}

def gradedHom_sameNative (h : PseudoMorphism.Hom b b')
    (ht : h.target=𝟙 _) (a : ℤ) :
    PseudoMorphism.Hom (graded C D b a) (graded C' D b' a) := by
  let hm := h.map (V:=BoundedCochain.quasiIso (ModuleCat K)) (BoundedWeightedCochain.gradedFunctor a) (fun g hg => hg a)
  let e := BoundedWeightedCochain.restrictedGradedComplexIso
    (algebraMap K ℂ) D.toWeighted a
  refine hm.postcompose e.hom (by exact inferInstanceAs (QuasiIso e.hom))
    e.hom (by exact inferInstanceAs (QuasiIso e.hom)) (𝟙 _) ?_
  change (BoundedWeightedCochain.gradedFunctor a).map h.target ≫ e.hom = e.hom ≫ 𝟙 _
  rw [ht]
  change (BoundedWeightedCochain.gradedFunctor a ⋙ BoundedCochain.forget (ModuleCat K)).map
    (𝟙 (BoundedWeightedCochain.restrict (algebraMap K ℂ) D.toWeighted)) ≫ e.hom = e.hom ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id,Category.id_comp,Category.comp_id]

theorem gradedAugmentation_sameNative_square
    (h : PseudoMorphism.Hom b b') (ht : h.target=𝟙 _)
    (hf : (algebraMap K ℂ).Flat) (a n : ℤ) :
    (ModuleCat.extendScalars (algebraMap K ℂ)).map
      (HomologicalComplex.homologyMap (h.source.weightGradedMap a) n) ≫
        (graded C' D b' a).augmentedCohomologyMap hf n =
      (graded C D b a).augmentedCohomologyMap hf n := by
  have hTarget : (gradedHom_sameNative h ht a).target =
      (restrictBoundedCochain (algebraMap K ℂ)).map (𝟙 (D.nativeGraded a).toBounded) := by
    change 𝟙 _ = (restrictBoundedCochain (algebraMap K ℂ)).map (𝟙 (D.nativeGraded a).toBounded)
    exact ((restrictBoundedCochain (algebraMap K ℂ)).map_id _).symm
  have hs := SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_square hf
    (gradedHom_sameNative h ht a) (𝟙 (D.nativeGraded a).toBounded) hTarget n
  change (ModuleCat.extendScalars (algebraMap K ℂ)).map
    (HomologicalComplex.homologyMap (h.source.weightGradedMap a) n) ≫
      (graded C' D b' a).augmentedCohomologyMap hf n =
    (graded C D b a).augmentedCohomologyMap hf n ≫
      HomologicalComplex.homologyMap (𝟙 (D.nativeGraded a).complex) n at hs
  dsimp only [BoundedWeightedCochain.graded,NativeFilteredCochain.toBounded] at hs ⊢
  rw [HomologicalComplex.homologyMap_id,Category.comp_id] at hs
  exact hs

end CodexAIGC.MixedHodge.WeightedSourceComparison