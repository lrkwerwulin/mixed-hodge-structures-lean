import CodexAIGCGenericEOneGradedCoherence
import CodexAIGCGenericEOneRestrictionCoherence
import CodexAIGCGenericEOneAugmentedDifferential
import CodexAIGCCoefficientAugmentedCohomologyAdjoint
import CodexAIGCComparisonAppendRealization
import CodexAIGCNativeWeightedComparison
import CodexAIGCFieldCoefficientHodgeComplex

/-! Prepared, unverified equality of the two actual E1 augmentations:
raw weighted κ with the page dictionary/counit, and Grβ with its true
cohomology augmentation. No scalar compatibility square is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.WeightedSourceComparison
open CategoryTheory Comparison
variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K ℝ] [IsScalarTower K ℝ ℂ]
  {C : BoundedWeightedCochain K} {D : BoundedNativeBifilteredCochain}
  (b : Comparison C D)

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
theorem eOneRestrictedComparison_graded (a n : ℤ) :
    (C.weighted.eOneComplexHomologyIso a n).hom ≫
      Comparison.BoundedCochain.comparisonCohomologyMap (ModuleCat K) (graded C D b a) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars (algebraMap K ℂ))
        (D.nativeGraded a).complex n).hom =
    BoundedWeightedCochain.restrictedEOneComparison (algebraMap K ℂ) b a n ≫
      (ModuleCat.restrictScalars (algebraMap K ℂ)).map
        (D.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom := by
  let p := b.map (V:=Comparison.BoundedCochain.quasiIso (ModuleCat K))
    (BoundedWeightedCochain.gradedFunctor a) (fun g hg => hg a)
  let e := BoundedWeightedCochain.restrictedGradedComplexIso (algebraMap K ℂ) D.toWeighted a
  have hs := BoundedWeightedCochain.eOneComparison_gradedCohomology b a n
  have hp := p.realize_postcompose_arrow
    (Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n)
    (Comparison.BoundedCochain.quasiIso_inverted_cohomology (ModuleCat K) n)
    e.hom (by exact inferInstanceAs (QuasiIso e.hom))
  have ht := BoundedWeightedCochain.restrictedEOneHomology (algebraMap K ℂ) D.toWeighted a n
  change _ = p.realize (Comparison.BoundedCochain.cohomologyFunctor (ModuleCat K) n)
    (Comparison.BoundedCochain.quasiIso_inverted_cohomology (ModuleCat K) n) ≫
    HomologicalComplex.homologyMap e.hom n at hp
  have h₁ := congrArg (fun q => (C.weighted.eOneComplexHomologyIso a n).hom ≫ q ≫
    (mappedCohomologyIso (ModuleCat.restrictScalars (algebraMap K ℂ))
      (D.nativeGraded a).complex n).hom) hp
  have h₂ := congrArg (fun q => q ≫ HomologicalComplex.homologyMap e.hom n ≫
    (mappedCohomologyIso (ModuleCat.restrictScalars (algebraMap K ℂ))
      (D.nativeGraded a).complex n).hom) hs
  have h₃ := congrArg (fun q =>
    b.realize (BoundedWeightedCochain.eOneFunctor a n)
      (BoundedWeightedCochain.filteredQuasiIso_inverted_eOne a n) ≫ q) ht.symm
  simp only [Category.assoc] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

omit [Algebra K ℝ] [IsScalarTower K ℝ ℂ] in
/-- The genuine scalar-augmented raw E1 comparison equals the graded HC
augmentation after the canonical E1/GrW-cohomology identifications. -/
theorem eOneAugmentation_coherence (a n : ℤ) :
    (ModuleCat.extendScalars (algebraMap K ℂ)).map
      (C.weighted.eOneComplexHomologyIso a n).hom ≫
      (graded C D b a).augmentedCohomologyMap
        (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)) n =
    BoundedWeightedCochain.augmentedEOneComparison (algebraMap K ℂ) b a n ≫
      (D.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom := by
  let F := ModuleCat.extendScalars (algebraMap K ℂ)
  have h := congrArg (fun g => F.map g) (eOneRestrictedComparison_graded b a n)
  simp only [Functor.map_comp] at h
  have hc := (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.naturality
    (D.bifiltered.toWeightedCochainComplex.eOneComplexHomologyIso a n).hom
  have h₁ := congrArg (fun q => F.map (C.weighted.eOneComplexHomologyIso a n).hom ≫ q)
    (Comparison.SourceLinearCoefficientPseudoMorphism.augmentedCohomologyMap_eq_moduleCounit
      (graded C D b a) (FieldCoefficientHodgeComplexData.complex_algebraMap_flat (K:=K)) n)
  have h₂ := congrArg (fun q => q ≫
    (ModuleCat.extendRestrictScalarsAdj (algebraMap K ℂ)).counit.app
      ((D.nativeGraded a).complex.homology n)) h
  have h₃ := congrArg (fun q =>
    F.map (BoundedWeightedCochain.restrictedEOneComparison (algebraMap K ℂ) b a n) ≫ q) hc
  simp only [Functor.map_comp,Category.assoc] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃
end CodexAIGC.MixedHodge.WeightedSourceComparison
