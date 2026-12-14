import CodexAIGCPetersSteenbrinkCh04CanonicalDirectImage
import CodexAIGCNativeObjectComplexDerivedGlobalSectionsIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.OpenInjectiveResolutionCohomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
  MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
  MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S : TopCat} (O : Opens S)

/-- An injective resolution of a native sheaf computes the cohomology of
its restriction on every open set by evaluating the original resolution there. -/
def iso (A : ModuleSheaf R S) (C : CochainComplex.Plus (ModuleSheaf R S))
    (a : (nativeSheafObjectAsBoundedComplex R S A).obj ⟶ C.obj) (ha : QuasiIso a)
    (hI : ∀ i : ℤ, Injective (C.obj.X i)) (n : ℕ) :
    (nativeDerivedGlobalSections R (TopCat.of O) n).obj
      ((TopCat.Sheaf.pullback (ModuleCat R) (openToSpace O)).obj A) ≅
    (((evaluationSheafFunctor R S O).mapHomologicalComplex (.up ℤ)).obj C.obj).homology (n : ℤ) := by
  let f := openToSpace O
  let F := TopCat.Sheaf.pullback (ModuleCat R) f
  letI : F.IsLeftAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isLeftAdjoint
  let J := inverseImageComplex R f C.obj
  let b := Classical.choose C.property
  letI : C.obj.IsStrictlyGE b := Classical.choose_spec C.property
  letI : J.IsStrictlyGE b := (CochainComplex.isStrictlyGE_iff J b).2 (fun i hi =>
    F.map_isZero (C.obj.isZero_of_isStrictlyGE b i hi))
  letI (i : ℤ) : Injective (J.X i) := by
    letI : Injective (C.obj.X i) := hI i
    exact OpenRestrictionInjective.pullback_injective R O (C.obj.X i)
  letI : J.IsKInjective := CochainComplex.isKInjective_of_injective J b
  let B := F.obj A
  let A₀ := (nativeSheafObjectAsBoundedComplex R S A).obj
  let B₀ := (nativeSheafObjectAsBoundedComplex R (TopCat.of O) B).obj
  let F₀ := F.mapHomologicalComplex (.up ℤ)
  let eA : A₀ ≅ (HomologicalComplex.single (ModuleSheaf R S) (.up ℤ) 0).obj A :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat A 0 0 rfl
  let eB : B₀ ≅ (HomologicalComplex.single _ (.up ℤ) 0).obj B :=
    HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat B 0 0 rfl
  let e : inverseImageComplex R f A₀ ≅ B₀ :=
    InverseImageHomology.complexIso R f A₀ ≪≫ F₀.mapIso eA ≪≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A ≪≫ eB.symm
  let q : B₀ ⟶ J := e.inv ≫ inverseImageComplexMap R f a
  letI : QuasiIso a := ha
  letI : QuasiIso (inverseImageComplexMap R f a) := InverseImageHomology.map_quasiIso R f a
  letI : QuasiIso q := inferInstanceAs (QuasiIso (e.inv ≫ inverseImageComplexMap R f a))
  exact (nativeObjectComplexDerivedGlobalSectionsIso R (TopCat.of O) B n).symm ≪≫
    nativeHypercohomologyAnyReplacementIso R (TopCat.of O)
      (nativeSheafObjectAsBoundedComplex R (TopCat.of O) B) J q (n : ℤ) ≪≫
    (homologyFunctor (ModuleCat R) (.up ℤ) (n : ℤ)).mapIso (openGlobalComplexIso R O C.obj)

#print axioms iso

end CodexAIGC.OpenInjectiveResolutionCohomology
