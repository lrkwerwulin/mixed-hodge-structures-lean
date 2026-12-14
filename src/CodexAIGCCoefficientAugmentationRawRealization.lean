import CodexAIGCWeightedShiftGradedRawDiagram
import CodexAIGCComparisonMappedAppend

/-! Prepared, unverified: a generic actual augmentation realization dictionary.
The counit stays an actual final map; no counit isomorphism is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory Comparison
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def augmentedRealizationFunctor (n : ℤ) : BoundedCochain (ModuleCat R) ⥤ ModuleCat S :=
  extendBoundedCochain f ⋙ BoundedCochain.cohomologyFunctor (ModuleCat S) n

theorem augmentedRealizationFunctor_inverts (hf : f.Flat) (n : ℤ) :
    (BoundedCochain.quasiIso (ModuleCat R)).IsInvertedBy
      (augmentedRealizationFunctor f n) := by
  intro X Y g hg
  exact BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n
    ((extendBoundedCochain f).map g) (extendBoundedCochain_quasiIso f hf g hg)

theorem augmentedCohomologyMap_eq_realize
    {X : BoundedCochain (ModuleCat R)} {Y : BoundedCochain (ModuleCat S)}
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    p.augmentedCohomologyMap hf n =
      (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
      p.realize (augmentedRealizationFunctor f n)
        (augmentedRealizationFunctor_inverts f hf n) ≫
      HomologicalComplex.homologyMap (coefficientCounit f Y) n := by
  letI := extendScalars_preservesHomology f hf
  have h := PseudoMorphism.realize_map (extendBoundedCochain f)
    (extendBoundedCochain_quasiIso f hf)
    (BoundedCochain.cohomologyFunctor (ModuleCat S) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n)
    (augmentedRealizationFunctor_inverts f hf n) p
  unfold augmentedCohomologyMap
  change _ ≫ (p.map (extendBoundedCochain f)
    (extendBoundedCochain_quasiIso f hf)).realize
    (BoundedCochain.cohomologyFunctor (ModuleCat S) n)
    (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n) ≫ _ = _
  rw [h]
  rfl

end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
