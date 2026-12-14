import CodexAIGCLocallyConstantModuleSheaf
import CodexAIGCLogarithmicWeightBelow
import CodexAIGCLogarithmicNonpositiveGradedCohomology
import CodexAIGCNativeComplexDerivedGlobalSectionsLowerBound
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso
import CodexAIGCNativeGlobalSectionsScalarComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.HolomorphicGradedGlobalZero

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.NativeSheafFilteredComplexData MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Only weight zero can contribute to the original degree-zero logarithmic
hypercohomology. -/
theorem isZero_of_ne (m : ℤ) (hm : m ≠ 0)
    (C : CochainComplex.Plus (ModuleSheaf ℂ X.space)) (hC : C.obj = (logWeight D).graded m) :
    IsZero (hypercohomology ℂ X.space C 0) := by
  letI : C.obj.IsStrictlyGE 1 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [hC]
    by_cases hh : m < 0
    · let F := HomologicalComplex.eval (ModuleSheaf ℂ X.space) (.up ℤ) n
      exact F.map_isZero (LogarithmicNegativeWeight.graded_zero D m hh)
    exact LogarithmicWeightBelow.term_zero D m n (by omega)
  exact nativeHypercohomology_isZero_of_isStrictlyGE ℂ X.space C 1 0 (by decide)

/-- The actual degree-zero weight grade has the original locally constant
sections as its hypercohomology, through the verified ordinary resolution. -/
def zeroIso (C : CochainComplex.Plus (ModuleSheaf ℂ X.space)) (hC : C.obj = (logWeight D).graded 0) :
    hypercohomology ℂ X.space C 0 ≃ₗ[ℂ] LocallyConstant (⊤ : Opens X.space) ℂ := by
  let T := X.space
  let he := LogarithmicNonpositiveGradedCohomology.exists_zero_augmentation D
  let f := Classical.choose he
  have hf : QuasiIso f := Classical.choose_spec he
  let W := CochainComplex.Plus.quasiIso (ModuleSheaf ℂ T)
  let F := nativeHypercohomologyFunctor ℂ T 0
  let f' : constantComplex ℂ T ⟶ C.obj := f ≫ eqToHom hC.symm
  letI : QuasiIso f := hf
  let hv : QuasiIso f' := inferInstanceAs (QuasiIso (f ≫ eqToHom hC.symm))
  let v : constantPlus ℂ T ⟶ C := ObjectProperty.homMk f'
  letI : IsIso (W.Q.map v) := Localization.inverts W.Q W v hv
  let a : hypercohomology ℂ T C 0 ≅ ordinaryCohomology ℂ T 0 :=
    (F.mapIso (asIso (W.Q.map v))).symm
  let A := constantSheaf ℂ T
  let e : nativeSheafObjectAsBoundedComplex ℂ T A ≅ constantPlus ℂ T :=
    ObjectProperty.isoMk _ (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl)
  let b := F.mapIso (W.Q.mapIso e.symm) ≪≫ nativeObjectComplexDerivedGlobalSectionsIso ℂ T A 0
  let c := (nativeDerivedGlobalSectionsZeroIso ℂ T).app A ≪≫ (globalSectionsWholeIso T ℂ).app A
  let d := (wholeSections T ℂ).mapIso (LocallyConstantModuleSheaf.constantIso ℂ T)
  exact (a ≪≫ b ≪≫ c ≪≫ d).toLinearEquiv

#print axioms isZero_of_ne
#print axioms zeroIso

end CodexAIGC.HolomorphicGradedGlobalZero
