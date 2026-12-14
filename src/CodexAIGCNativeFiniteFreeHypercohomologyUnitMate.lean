import CodexAIGCNativeFiniteFreeUnitReplacementSquare
import CodexAIGCNativeGlobalSectionsScalarCohomologyMate

/-! Actual: the finite-free canonical Hn scalar isomorphism is exactly
the old unit-specialized source-linear hypercohomology mate, not an
independently chosen object isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory CategoryTheory.Limits HomologicalComplex NativeModuleSheaves Comparison
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)
  {ι : Type} [Fintype ι] (b : Module.Basis ι R (NativeFiniteFreeCoefficients.scalarModule f))

lemma finiteFreeHypercohomologyScalarIso_eq_unitMate (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (finiteFreeHypercohomologyScalarIso X f b C n).hom =
      sourceLinearSheafHypercohomologyMate X f hf
        (PseudoMorphism.direct (finiteFreeComplexUnit X f C)) n := by
  let T := ModuleCat.extendScalars f
  let U := ModuleCat.restrictScalars f
  let H := hypercohomologyComparisonFunctor X R n
  let I := nativePlusInjectiveComplex R X C
  let e := finiteFreeExtendedComplexComputedIso X f b C n
  let adj := ModuleCat.extendRestrictScalarsAdj f
  letI := moduleExtension_preservesSmallLimits f b
  letI : T.Additive := Functor.additive_of_preserves_binary_products T
  letI : T.PreservesHomology :=
    ((Functor.exact_tfae T).out 3 2).mp
      (show PreservesFiniteLimits T ∧ PreservesFiniteColimits T from ⟨inferInstance, inferInstance⟩)
  have hs := finiteFreeComplexUnit_replacement_square X f b hf C n
  have hm := globalSectionsScalarComparison_cohomology_adjoint X f hf I
    (nativePlusLowerBound R X C - 1) n
  have hc := finiteFreeHypercohomologyScalarIso_canonical_resolution_square X f b C n
  have hOld : sourceLinearSheafHypercohomologyMate X f hf
      (PseudoMorphism.direct (finiteFreeComplexUnit X f C)) n =
      (adj.homEquiv _ _).symm
        (H.map (finiteFreeComplexUnit X f C) ≫
          (flatRestrictHypercohomologyIso X f hf ((extendPlusFunctor X f).obj C) n).hom) := by
    simp only [sourceLinearSheafHypercohomologyMate, PseudoMorphism.realize_direct]
    rfl
  apply (cancel_mono e.hom).mp
  have h₁ := adj.homEquiv_naturality_right_symm
    (H.map (finiteFreeComplexUnit X f C) ≫
      (flatRestrictHypercohomologyIso X f hf ((extendPlusFunctor X f).obj C) n).hom) e.hom
  have h₂ := congrArg (fun t => (adj.homEquiv _ _).symm t) hs
  have h₃ := adj.homEquiv_naturality_left_symm
    (nativeHypercohomologyComputedIso R X C n).hom
    (homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (complexUnit X f I)) n ≫
      homologyMap ((NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f)
        (.up ℤ)).app ((extendComplex X f).obj I)).hom n ≫
      (mappedCohomologyIso U (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
        ((extendComplex X f).obj I)) n).hom)
  have h₄ := congrArg (fun t => T.map (nativeHypercohomologyComputedIso R X C n).hom ≫ t) hm.symm
  simp only [Category.assoc] at h₁ h₂ h₃ h₄ hc
  have hfinal := ((h₁.symm.trans h₂).trans h₃).trans h₄
  convert hc.trans hfinal.symm using 1
  rfl


include b in
lemma finiteFreeHypercohomology_unitMate_isIso (hf : f.Flat)
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate X f hf
      (PseudoMorphism.direct (finiteFreeComplexUnit X f C)) n) := by
  rw [← finiteFreeHypercohomologyScalarIso_eq_unitMate X f b hf C n]
  infer_instance

omit [Fintype ι] in
include b in
lemma finiteFreeCoefficient_flat : f.Flat := by
  letI : Module.Free R (NativeFiniteFreeCoefficients.scalarModule f) := Module.Free.of_basis b
  have h : Module.Flat R (NativeFiniteFreeCoefficients.scalarModule f) := inferInstance
  unfold RingHom.Flat
  exact h
lemma finiteFreeHypercohomologyScalarIso_eq_canonicalUnitMate
    (C : CochainComplex.Plus (ModuleSheaf R X)) (n : ℤ) :
    (finiteFreeHypercohomologyScalarIso X f b C n).hom =
      sourceLinearSheafHypercohomologyMate X f (finiteFreeCoefficient_flat f b)
        (PseudoMorphism.direct (finiteFreeComplexUnit X f C)) n :=
  finiteFreeHypercohomologyScalarIso_eq_unitMate X f b (finiteFreeCoefficient_flat f b) C n
end CodexAIGC.MixedHodge.NativeSheafCoefficients






