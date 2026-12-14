import CodexAIGCNativeSheafHypercohomologyUnitMate
import CodexAIGCComparisonFunctorTransport

/-! Actual: every complete raw comparison zigzag factors its
canonical scalar hypercohomology mate through the actual extended zigzag
and actual counit. No invertibility of this mate is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

lemma extendedHypercohomologyComparison_inverts (hf : f.Flat) (n : ℤ) :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).IsInvertedBy
      (extendPlusFunctor X f ⋙ hypercohomologyComparisonFunctor X S n ⋙
        ModuleCat.restrictScalars f) := by
  intro C D g hg
  letI := hypercohomologyComparisonFunctor_inverts X S n
    ((extendPlusFunctor X f).map g) (extendPlusFunctor_quasiIso X f hf g hg)
  change IsIso ((ModuleCat.restrictScalars f).map _)
  infer_instance

lemma sourceLinearSheafAugmentedMorphism_restriction (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) (n : ℤ) :
    p.realize
        (extendPlusFunctor X f ⋙ hypercohomologyComparisonFunctor X S n ⋙
          ModuleCat.restrictScalars f)
        (extendedHypercohomologyComparison_inverts X f hf n) ≫
      (ModuleCat.restrictScalars f).map
        ((hypercohomologyComparisonFunctor X S n).map (plusCounit X f D)) =
    (ModuleCat.restrictScalars f).map
      ((nativeHypercohomologyFunctor S X n).map
        (sourceLinearSheafAugmentedMorphism X f hf p)) := by
  let E := extendPlusFunctor X f
  let Q := (CochainComplex.Plus.quasiIso (ModuleSheaf S X)).Q
  let H := nativeHypercohomologyFunctor S X n
  let U := ModuleCat.restrictScalars f
  have hEH : (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).IsInvertedBy
      (E ⋙ Q ⋙ H) := by
    intro A B g hg
    exact hypercohomologyComparisonFunctor_inverts X S n (E.map g)
      (extendPlusFunctor_quasiIso X f hf g hg)
  have hmap := p.realize_map E (extendPlusFunctor_quasiIso X f hf)
    (Q ⋙ H) (hypercohomologyComparisonFunctor_inverts X S n) hEH
  have hpost := (p.map E (extendPlusFunctor_quasiIso X f hf)).realize_postcomp
    Q (plusLocalization_inverts X S) H (hypercohomologyComparisonFunctor_inverts X S n)
  have hU := p.realize_postcomp (E ⋙ Q ⋙ H) hEH U
    (extendedHypercohomologyComparison_inverts X f hf n)
  simp only [sourceLinearSheafAugmentedMorphism, Functor.map_comp]
  rw [hpost, hmap, hU]
  rfl

lemma sourceLinearSheafHypercohomologyMate_augmentation_factor (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D) (n : ℤ) :
    sourceLinearSheafHypercohomologyMate X f hf p n =
      sourceLinearSheafUnitHypercohomologyMate X f hf C n ≫
        (nativeHypercohomologyFunctor S X n).map
          (sourceLinearSheafAugmentedMorphism X f hf p) := by
  let H := hypercohomologyComparisonFunctor X R n
  let U := ModuleCat.restrictScalars f
  let adj := ModuleCat.extendRestrictScalarsAdj f
  let τ := hypercohomologyUnitRestriction X f hf n
  have hp := p.realize_naturality τ (hypercohomologyComparisonFunctor_inverts X R n)
    (extendedHypercohomologyComparison_inverts X f hf n)
  have hs := congrArg (fun t => t ≫ U.map
      ((hypercohomologyComparisonFunctor X S n).map (plusCounit X f D))) hp
  simp only [Category.assoc] at hs
  dsimp only [τ, U] at hs
  rw [hypercohomologyUnitRestriction_counit] at hs
  rw [sourceLinearSheafAugmentedMorphism_restriction X f hf p n] at hs
  unfold sourceLinearSheafUnitHypercohomologyMate
  unfold sourceLinearSheafHypercohomologyMate
  rw [PseudoMorphism.realize_direct]
  rw [← adj.homEquiv_naturality_right_symm]
  exact congrArg
    ((adj.homEquiv (H.obj C) ((hypercohomologyComparisonFunctor X S n).obj D)).symm)
    hs.symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients