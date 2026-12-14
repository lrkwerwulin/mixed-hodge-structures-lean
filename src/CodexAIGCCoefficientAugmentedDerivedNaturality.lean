import CodexAIGCCoefficientAugmentedNaturality
import CodexAIGCBoundedComparisonNaturality

/-! The actual augmented derived morphism is natural in the full component
comparison diagrams. No derived commutative square is an input.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u w
namespace CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism
open CategoryTheory
variable {R S : Type u} [CommRing R] [CommRing S]
  [HasDerivedCategory.{w} (ModuleCat.{u} S)]
  {f : R →+* S} {X X' : BoundedCochain (ModuleCat.{u} R)}
  {Y Y' : BoundedCochain (ModuleCat.{u} S)}
  {p : SourceLinearCoefficientPseudoMorphism f X Y}
  {q : SourceLinearCoefficientPseudoMorphism f X' Y'}

theorem augmentedDerivedMorphism_square (hf : f.Flat)
    (h : Comparison.PseudoMorphism.Hom p q) (g : Y ⟶ Y')
    (hg : h.target = (restrictBoundedCochain f).map g) :
    DerivedCategory.Q.map ((extendBoundedCochain f).map h.source) ≫
      q.augmentedDerivedMorphism hf =
    p.augmentedDerivedMorphism hf ≫ DerivedCategory.Q.map g := by
  let hm := h.map (extendBoundedCochain f) (extendBoundedCochain_quasiIso f hf)
  have hs := BoundedCochain.derivedMorphism_square hm
  change DerivedCategory.Q.map ((extendBoundedCochain f).map h.source) ≫
      BoundedCochain.derivedMorphism (ModuleCat S) (extendPseudoMorphism f hf q) =
    BoundedCochain.derivedMorphism (ModuleCat S) (extendPseudoMorphism f hf p) ≫
      DerivedCategory.Q.map ((extendBoundedCochain f).map h.target) at hs
  rw [hg] at hs
  have hc : DerivedCategory.Q.map
      ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g)) ≫
      DerivedCategory.Q.map (coefficientCounit f Y') =
    DerivedCategory.Q.map (coefficientCounit f Y) ≫ DerivedCategory.Q.map g := by
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    exact congrArg (fun (a :
      ((extendBoundedCochain f).obj ((restrictBoundedCochain f).obj Y)).complex ⟶ Y'.complex) =>
        DerivedCategory.Q.map a) (coefficientCounit_naturality f g)
  unfold augmentedDerivedMorphism
  calc
    _ = (BoundedCochain.derivedMorphism (ModuleCat S) (extendPseudoMorphism f hf p) ≫
      DerivedCategory.Q.map ((extendBoundedCochain f).map ((restrictBoundedCochain f).map g))) ≫
      DerivedCategory.Q.map (coefficientCounit f Y') := by
        simpa only [Category.assoc] using congrArg
          (fun a => a ≫ DerivedCategory.Q.map (coefficientCounit f Y')) hs
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun a =>
        BoundedCochain.derivedMorphism (ModuleCat S) (extendPseudoMorphism f hf p) ≫ a) hc
end CodexAIGC.MixedHodge.Comparison.SourceLinearCoefficientPseudoMorphism