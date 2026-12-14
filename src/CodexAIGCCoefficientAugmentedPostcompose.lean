import CodexAIGCComparisonMappedAppend
import CodexAIGCCoefficientAugmentedNaturality

/-! Prepared, unverified: actual postcomposition of a source-linear
comparison induces postcomposition on augmented Hn. The proof uses the real
extension/restriction counit naturality; the counit itself need not be an iso. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {X : BoundedCochain (ModuleCat.{u} R)}
  {Y Y' : BoundedCochain (ModuleCat.{u} S)}

theorem augmentedCohomologyMap_postcompose
    (p : SourceLinearCoefficientPseudoMorphism f X Y) (hf : f.Flat)
    (g : Y ⟶ Y')
    (hg : BoundedCochain.quasiIso (ModuleCat R) ((restrictBoundedCochain f).map g))
    (n : ℤ) :
    augmentedCohomologyMap (f:=f) (Y:=Y' )
      (p.postcompose ((restrictBoundedCochain f).map g) hg) hf n =
      p.augmentedCohomologyMap hf n ≫ HomologicalComplex.homologyMap g n := by
  letI := extendScalars_preservesHomology f hf
  have hr : BoundedCochain.comparisonCohomologyMap (ModuleCat S)
      (extendPseudoMorphism f hf (p.postcompose ((restrictBoundedCochain f).map g) hg)) n =
      BoundedCochain.comparisonCohomologyMap (ModuleCat S)
        (extendPseudoMorphism f hf p) n ≫
          HomologicalComplex.homologyMap
            ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g)) n := by
    change ((p.postcompose ((restrictBoundedCochain f).map g) hg).map
      (extendBoundedCochain f) (extendBoundedCochain_quasiIso f hf)).realize
        (BoundedCochain.cohomologyFunctor (ModuleCat S) n)
        (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n) =
      (p.map (extendBoundedCochain f) (extendBoundedCochain_quasiIso f hf)).realize
        (BoundedCochain.cohomologyFunctor (ModuleCat S) n)
        (BoundedCochain.quasiIso_inverted_cohomology (ModuleCat S) n) ≫ _
    rw [PseudoMorphism.map_postcompose,PseudoMorphism.realize_postcompose_arrow]
    rfl
  have hc : HomologicalComplex.homologyMap
      ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g)) n ≫
        HomologicalComplex.homologyMap (coefficientCounit f Y') n =
      HomologicalComplex.homologyMap (coefficientCounit f Y) n ≫
        HomologicalComplex.homologyMap g n := by
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun a => HomologicalComplex.homologyMap a n)
      (coefficientCounit_naturality f g)
  unfold augmentedCohomologyMap
  rw [hr]
  simpa only [Category.assoc] using congrArg (fun a =>
    (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
      BoundedCochain.comparisonCohomologyMap (ModuleCat S)
        (extendPseudoMorphism f hf p) n ≫ a) hc

end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism