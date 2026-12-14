import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality
import CodexAIGCNativeSheafPlusCoefficientAdjunction

/-! Actual: actual flat hypercohomology restriction comparison
as a natural isomorphism, and the genuine scalar-extension unit mate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def flatRestrictHypercohomologyNatIso (hf : f.Flat) (n : ℤ) :
    restrictPlusFunctor X f ⋙ hypercohomologyComparisonFunctor X R n ≅
      hypercohomologyComparisonFunctor X S n ⋙ ModuleCat.restrictScalars f :=
  NatIso.ofComponents (fun C => flatRestrictHypercohomologyIso X f hf C n)
    (fun g => flatRestrictHypercohomologyIso_naturality X f hf g n)

def hypercohomologyUnitRestriction (hf : f.Flat) (n : ℤ) :
    hypercohomologyComparisonFunctor X R n ⟶
      extendPlusFunctor X f ⋙ hypercohomologyComparisonFunctor X S n ⋙
        ModuleCat.restrictScalars f where
  app C := (hypercohomologyComparisonFunctor X R n).map (plusUnit X f C) ≫
    (flatRestrictHypercohomologyIso X f hf ((extendPlusFunctor X f).obj C) n).hom
  naturality := by
    intro C D g
    let H := hypercohomologyComparisonFunctor X R n
    have hu := congrArg H.map ((plusCoefficientAdjunction X f).unit.naturality g)
    have hs := flatRestrictHypercohomologyIso_naturality X f hf
      ((extendPlusFunctor X f).map g) n
    simp only [Functor.map_comp] at hu
    change H.map g ≫ H.map (plusUnit X f D) =
      H.map (plusUnit X f C) ≫ H.map (restrictPlusMap X f ((extendPlusFunctor X f).map g)) at hu
    change H.map g ≫ (H.map (plusUnit X f D) ≫ _) = _
    rw [← Category.assoc, hu, Category.assoc, hs]
    rfl

def sourceLinearSheafUnitHypercohomologyMate (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :=
  sourceLinearSheafHypercohomologyMate X f hf
    (PseudoMorphism.direct (plusUnit X f C)) n

lemma hypercohomologyUnitRestriction_counit (hf : f.Flat)
    (D : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    (hypercohomologyUnitRestriction X f hf n).app (restrictPlus X f D) ≫
      (ModuleCat.restrictScalars f).map
        ((hypercohomologyComparisonFunctor X S n).map (plusCounit X f D)) =
      (flatRestrictHypercohomologyIso X f hf D n).hom := by
  let H := hypercohomologyComparisonFunctor X R n
  have hs := flatRestrictHypercohomologyIso_naturality X f hf (plusCounit X f D) n
  have ht := congrArg H.map ((plusCoefficientAdjunction X f).right_triangle_components D)
  simp only [Functor.map_comp] at ht
  change H.map (plusUnit X f (restrictPlus X f D)) ≫
    H.map (restrictPlusMap X f (plusCounit X f D)) = H.map (𝟙 _) at ht
  rw [CategoryTheory.Functor.map_id] at ht
  change (H.map (plusUnit X f (restrictPlus X f D)) ≫ _) ≫ _ = _
  rw [Category.assoc, ← hs, ← Category.assoc]
  rw [ht, Category.id_comp]

end CodexAIGC.MixedHodge.NativeSheafCoefficients