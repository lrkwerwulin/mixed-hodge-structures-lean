import CodexAIGCSourceLinearCoefficientComparisons
import CodexAIGCComparisonDerivedCohomology
import CodexAIGCDerivedHomologyDetection

/-! The genuine augmented comparison across coefficient rings induces a
derived isomorphism when its actual augmented cohomology maps are invertible.
No quasi-isomorphism of the extension/restriction counit is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u w
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} S)]
  {f : R →+* S} {X : BoundedCochain (ModuleCat.{u} R)}
  {Y : BoundedCochain (ModuleCat.{u} S)}

theorem augmentedDerivedMorphism_cohomology
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat) (n : ℤ) :
    letI := extendScalars_preservesHomology f hf
    (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app
        ((extendBoundedCochain f).obj X) ≫
      (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).hom ≫
        p.augmentedCohomologyMap hf n =
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
        (p.augmentedDerivedMorphism hf) ≫
          (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app Y := by
  letI := extendScalars_preservesHomology f hf
  have hn :
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
          (DerivedCategory.Q.map (coefficientCounit f Y)) ≫
        (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app Y =
      (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app
          ((extendBoundedCochain f).obj ((restrictBoundedCochain f).obj Y)) ≫
        HomologicalComplex.homologyMap (coefficientCounit f Y) n := by
    exact (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.naturality
      (coefficientCounit f Y)
  unfold augmentedCohomologyMap augmentedDerivedMorphism
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc, BoundedCochain.derivedMorphism_cohomology]
  simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
    congrArg (fun t =>
      (DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
        (BoundedCochain.derivedMorphism (ModuleCat.{u} S)
          (extendPseudoMorphism f hf p)) ≫ t) hn.symm

theorem augmentedDerivedMorphism_isIso
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (hp : p.IsAugmentedPseudoIso hf) : IsIso (p.augmentedDerivedMorphism hf) := by
  letI := extendScalars_preservesHomology f hf
  apply derived_isIso_of_homology_isIso
  intro n
  letI := hp n
  letI : IsIso ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app Y) :=
    ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).app Y).isIso_hom
  letI : IsIso ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app
      ((extendBoundedCochain f).obj X)) :=
    ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).app
      ((extendBoundedCochain f).obj X)).isIso_hom
  have he := p.augmentedDerivedMorphism_cohomology hf n
  have hcomp : IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
          (p.augmentedDerivedMorphism hf) ≫
        (BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app Y) := by
    rw [← he]
    infer_instance
  letI := hcomp
  exact IsIso.of_isIso_comp_right
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} S) n).map
      (p.augmentedDerivedMorphism hf))
    ((BoundedCochain.derivedCohomologyIso (ModuleCat.{u} S) n).hom.app Y)

def augmentedDerivedIso
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (hp : p.IsAugmentedPseudoIso hf) :
    DerivedCategory.Q.obj ((extendBoundedCochain f).obj X).complex ≅
      DerivedCategory.Q.obj Y.complex := by
  letI := p.augmentedDerivedMorphism_isIso hf hp
  exact asIso (p.augmentedDerivedMorphism hf)

end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
