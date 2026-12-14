import CodexAIGCComparisonMappedHom
import CodexAIGCCoefficientCounitNaturality

/-! Augmented cohomology comparison naturality from actual zigzag diagrams.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {X X' : BoundedCochain (ModuleCat.{u} R)}
  {Y Y' : BoundedCochain (ModuleCat.{u} S)}
  {p : SourceLinearCoefficientPseudoMorphism f X Y}
  {q : SourceLinearCoefficientPseudoMorphism f X' Y'}

theorem augmentedCohomologyMap_square (hf : f.Flat)
    (h : Comparison.PseudoMorphism.Hom p q) (g : Y ⟶ Y')
    (hg : h.target = (restrictBoundedCochain f).map g) (n : ℤ) :
    (ModuleCat.extendScalars f).map (HomologicalComplex.homologyMap h.source n) ≫
      q.augmentedCohomologyMap hf n =
    p.augmentedCohomologyMap hf n ≫ HomologicalComplex.homologyMap g n := by
  letI := extendScalars_preservesHomology f hf
  let hm := h.map (extendBoundedCochain f) (extendBoundedCochain_quasiIso f hf)
  have hs := BoundedCochain.comparisonCohomologyMap_square hm n
  dsimp only [hm,PseudoMorphism.Hom.map,PseudoMorphism.map] at hs
  change HomologicalComplex.homologyMap ((extendBoundedCochain f).map h.source) n ≫
      BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf q) n =
    BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf p) n ≫
      HomologicalComplex.homologyMap ((extendBoundedCochain f).map h.target) n at hs
  rw [hg] at hs
  have hc : HomologicalComplex.homologyMap
      ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g)) n ≫
      HomologicalComplex.homologyMap (coefficientCounit f Y') n =
    HomologicalComplex.homologyMap (coefficientCounit f Y) n ≫
      HomologicalComplex.homologyMap g n := by
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun (a :
      ((extendBoundedCochain f).obj ((restrictBoundedCochain f).obj Y)).complex ⟶ Y'.complex) =>
        HomologicalComplex.homologyMap a n) (coefficientCounit_naturality f g)
  have hn := mappedCohomologyIso_naturality (F:=ModuleCat.extendScalars f) h.source n
  have hi : (ModuleCat.extendScalars f).map (HomologicalComplex.homologyMap h.source n) ≫
      (mappedCohomologyIso (ModuleCat.extendScalars f) X'.complex n).inv =
    (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
      HomologicalComplex.homologyMap ((extendBoundedCochain f).map h.source) n := by
    have hh := congrArg (fun a =>
      (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫ a ≫
      (mappedCohomologyIso (ModuleCat.extendScalars f) X'.complex n).inv) hn
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id,
      Iso.inv_hom_id_assoc] at hh
    exact hh.symm
  unfold augmentedCohomologyMap
  calc
    _ = (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
      (HomologicalComplex.homologyMap ((extendBoundedCochain f).map h.source) n ≫
        BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf q) n) ≫
      HomologicalComplex.homologyMap (coefficientCounit f Y') n := by
        simpa only [Category.assoc] using congrArg (fun a => a ≫
          BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf q) n ≫
          HomologicalComplex.homologyMap (coefficientCounit f Y') n) hi
    _ = (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
      (BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf p) n ≫
        HomologicalComplex.homologyMap ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g)) n) ≫
      HomologicalComplex.homologyMap (coefficientCounit f Y') n :=
        congrArg (fun a => (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫ a ≫
          HomologicalComplex.homologyMap (coefficientCounit f Y') n) hs
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun a =>
        (mappedCohomologyIso (ModuleCat.extendScalars f) X.complex n).inv ≫
        BoundedCochain.comparisonCohomologyMap (ModuleCat S) (extendPseudoMorphism f hf p) n ≫ a) hc
end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism