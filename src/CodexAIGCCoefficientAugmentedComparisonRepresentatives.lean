import CodexAIGCCoefficientAugmentedDerivedComparison
import CodexAIGCDerivedComparisonRepresentatives

/-! An actual bounded comparison representative of the coefficient-augmented
derived map. Its cohomology maps agree with the actual augmentation; neither
the existence of this representative nor its quasi-isomorphism is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u w
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} S)]
  {f : R →+* S} {X : BoundedCochain (ModuleCat.{u} R)}
  {Y : BoundedCochain (ModuleCat.{u} S)}

theorem exists_augmentedPseudoIso
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (hp : p.IsAugmentedPseudoIso hf) :
    ∃ q : BoundedCochain.PseudoMorphism (ModuleCat.{u} S)
      ((extendBoundedCochain f).obj X) Y,
      q.IsPseudoIso ∧
        BoundedCochain.derivedMorphism (ModuleCat.{u} S) q =
          p.augmentedDerivedMorphism hf :=
  BoundedCochain.exists_pseudoIso_of_derived_isIso (ModuleCat.{u} S)
    (p.augmentedDerivedMorphism hf) (p.augmentedDerivedMorphism_isIso hf hp)

theorem representative_cohomology_eq_augmented
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (q : BoundedCochain.PseudoMorphism (ModuleCat.{u} S)
      ((extendBoundedCochain f).obj X) Y)
    (hq : BoundedCochain.derivedMorphism (ModuleCat.{u} S) q =
      p.augmentedDerivedMorphism hf) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    BoundedCochain.comparisonCohomologyMap (ModuleCat.{u} S) q n =
      (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).hom ≫
        p.augmentedCohomologyMap hf n := by
  letI := extendScalars_preservesHomology f hf
  apply (cancel_epi
    ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app
      ((extendBoundedCochain f).obj X))).mp
  rw [BoundedCochain.derivedMorphism_cohomology, hq]
  simpa only [Category.assoc] using
    (p.augmentedDerivedMorphism_cohomology hf n).symm

end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
