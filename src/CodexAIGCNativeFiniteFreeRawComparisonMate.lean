import CodexAIGCNativeSheafHypercohomologyAugmentationFactor
import CodexAIGCNativeFiniteFreeHypercohomologyUnitMate

/-! Actual: actual finite-free extension and the original
sheaf augmented comparison isomorphism imply invertibility of the canonical
raw-comparison hypercohomology mate. The complete raw zigzag is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι]
  (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))

include b in
lemma sourceLinearSheafHypercohomologyMate_isIso_of_finiteFree (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R X)}
    {D : CochainComplex.Plus (ModuleSheaf S X)}
    (p : SourceLinearSheafComparison X f C D)
    [IsIso (sourceLinearSheafAugmentedMorphism X f hf p)] (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate X f hf p n) := by
  letI : IsIso (sourceLinearSheafUnitHypercohomologyMate X f hf C n) := by
    simpa only [sourceLinearSheafUnitHypercohomologyMate, plusUnit,
      finiteFreeComplexUnit] using finiteFreeHypercohomology_unitMate_isIso X f b hf C n
  rw [sourceLinearSheafHypercohomologyMate_augmentation_factor]
  infer_instance

end CodexAIGC.MixedHodge.NativeSheafCoefficients