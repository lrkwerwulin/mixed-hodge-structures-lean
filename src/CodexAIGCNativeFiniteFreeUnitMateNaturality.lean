import CodexAIGCNativeFiniteFreeHypercohomologyUnitMate
import CodexAIGCNativeSheafHypercohomologyUnitMate

/-! Actual: the finite-free canonical scalar comparison
uses the actual Plus unit and is natural on whole bounded-below complexes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma finiteFreeComplexUnit_eq_plusUnit (C : CochainComplex.Plus (ModuleSheaf R X)) :
    finiteFreeComplexUnit X f C = plusUnit X f C := by
  apply ObjectProperty.hom_ext
  rfl

variable {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))

lemma finiteFreeHypercohomologyScalarIso_eq_unitAlias (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (finiteFreeHypercohomologyScalarIso X f b C n).hom =
      sourceLinearSheafUnitHypercohomologyMate X f hf C n := by
  unfold sourceLinearSheafUnitHypercohomologyMate
  rw [← finiteFreeComplexUnit_eq_plusUnit]
  exact finiteFreeHypercohomologyScalarIso_eq_unitMate X f b hf C n

lemma finiteFreeHypercohomologyScalarIso_plus_naturality
    {C D : CochainComplex.Plus (ModuleSheaf R X)} (g : C ⟶ D) (n : ℤ) :
    (ModuleCat.extendScalars f).map ((hypercohomologyComparisonFunctor X R n).map g) ≫
        (finiteFreeHypercohomologyScalarIso X f b D n).hom =
      (finiteFreeHypercohomologyScalarIso X f b C n).hom ≫
        (hypercohomologyComparisonFunctor X S n).map ((extendPlusFunctor X f).map g) := by
  let hf := finiteFreeCoefficient_flat f b
  let adj := ModuleCat.extendRestrictScalarsAdj f
  have h := congrArg (fun t => (adj.homEquiv _ _).symm t)
    ((hypercohomologyUnitRestriction X f hf n).naturality g)
  change (adj.homEquiv _ _).symm
      ((hypercohomologyComparisonFunctor X R n).map g ≫
        (hypercohomologyUnitRestriction X f hf n).app D) =
    (adj.homEquiv _ _).symm
      ((hypercohomologyUnitRestriction X f hf n).app C ≫
        (ModuleCat.restrictScalars f).map
          ((hypercohomologyComparisonFunctor X S n).map ((extendPlusFunctor X f).map g))) at h
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_right_symm] at h
  have hu (A : CochainComplex.Plus (ModuleSheaf R X)) :
      (adj.homEquiv _ _).symm ((hypercohomologyUnitRestriction X f hf n).app A) =
        sourceLinearSheafUnitHypercohomologyMate X f hf A n := by
    simp only [hypercohomologyUnitRestriction, sourceLinearSheafUnitHypercohomologyMate,
      sourceLinearSheafHypercohomologyMate, PseudoMorphism.realize_direct]
    rfl
  rw [hu C, hu D] at h
  rw [finiteFreeHypercohomologyScalarIso_eq_unitAlias X f b hf C n,
    finiteFreeHypercohomologyScalarIso_eq_unitAlias X f b hf D n]
  exact h

def finiteFreeHypercohomologyScalarNatIso (n : ℤ) :
    hypercohomologyComparisonFunctor X R n ⋙ ModuleCat.extendScalars f ≅
      extendPlusFunctor X f ⋙ hypercohomologyComparisonFunctor X S n :=
  NatIso.ofComponents (fun C => finiteFreeHypercohomologyScalarIso X f b C n)
    (fun g => finiteFreeHypercohomologyScalarIso_plus_naturality X f b g n)

end CodexAIGC.MixedHodge.NativeSheafCoefficients
