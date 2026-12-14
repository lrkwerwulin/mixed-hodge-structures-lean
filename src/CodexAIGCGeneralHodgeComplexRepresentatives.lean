import CodexAIGCGeneralHodgeComplexCohomology
import CodexAIGCCoefficientAugmentedComparisonRepresentatives
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex
open CategoryTheory Comparison
variable {R : Subring ℝ} [IsNoetherianRing R] [CanonicalRationalization.HasField R]
  {m : ℤ} (H : GeneralCoefficientHodgeComplex R m)
  [HasDerivedCategory (ModuleCat ℂ)]

/-- The source comparison actually has a bounded complex-linear pseudo-
isomorphism representative after scalar extension. A roof is not an input. -/
theorem exists_augmentedComparisonPseudoIso :
    ∃ q : BoundedCochain.PseudoMorphism (ModuleCat ℂ)
      ((extendBoundedCochain (algebraMap R ℂ)).obj H.source) H.native.toBounded,
      q.IsPseudoIso ∧ BoundedCochain.derivedMorphism (ModuleCat ℂ) q = H.augmentedDerivedIso.hom := by
  exact H.comparison.exists_augmentedPseudoIso
    (CanonicalRationalization.complex_algebraMap_flat R) H.comparison_iso

/-- Every representative of the actual derived augmentation induces its
actual cohomology map, rather than an assumed filtration comparison. -/
theorem representative_cohomology_eq
    (q : BoundedCochain.PseudoMorphism (ModuleCat ℂ)
      ((extendBoundedCochain (algebraMap R ℂ)).obj H.source) H.native.toBounded)
    (hq : BoundedCochain.derivedMorphism (ModuleCat ℂ) q = H.augmentedDerivedIso.hom) (n : ℤ) :
    letI := extendScalars_preservesHomology (algebraMap R ℂ)
      (CanonicalRationalization.complex_algebraMap_flat R)
    BoundedCochain.comparisonCohomologyMap (ModuleCat ℂ) q n =
      (mappedCohomologyIso (ModuleCat.extendScalars (algebraMap R ℂ)) H.source.complex n).hom ≫
        H.comparison.augmentedCohomologyMap (CanonicalRationalization.complex_algebraMap_flat R) n :=
  H.comparison.representative_cohomology_eq_augmented
    (CanonicalRationalization.complex_algebraMap_flat R) q hq n
end CodexAIGC.MixedHodge.GeneralCoefficientHodgeComplex