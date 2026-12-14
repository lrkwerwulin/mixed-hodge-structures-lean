import CodexAIGCZeroSheafFiltrations
import CodexAIGCNativeGeneralSheafMixedHodgeComplex
import CodexAIGCNativeBoundedBelowResolutionAdditive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.ZeroSheafConsequences
open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.NativeSheafFilteredComplexData
variable {R S : Type} [CommRing R] [CommRing S] {T : TopCat}

theorem plus_zero (C : CochainComplex.Plus (ModuleSheaf R T)) (h : IsZero C.obj) :
    IsZero C := by
  rw [IsZero.iff_id_eq_zero]
  apply ObjectProperty.hom_ext
  exact h.eq_of_src _ _

theorem restrict_zero (f : R →+* S) {C : Complex S T} (h : IsZero C) :
    IsZero ((restrictComplex T f).obj C) := by
  letI : (restrictComplex T f).PreservesZeroMorphisms := by
    dsimp only [restrictComplex]
    infer_instance
  exact (restrictComplex T f).map_isZero h

theorem graded_zero (C : BoundedFiltered R T) (h : IsZero C.complex) (a : ℤ) :
    IsZero (C.weight.graded a) := by
  exact IsZero.of_epi (cokernel.π (C.weight.gradedInclusion a))
    (IsZero.of_mono (C.weight.step a).arrow h)

theorem hyper_zero (C : CochainComplex.Plus (ModuleSheaf R T))
    (h : IsZero C.obj) (n : ℤ) :
    IsZero ((hypercohomologyComparisonFunctor T R n).obj C) := by
  let E := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  let e : hypercohomologyComparisonFunctor T R n ≅
      nativeBoundedBelowGlobalSectionsFunctor R T ⋙ E :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (nativeComplexDerivedGlobalSectionsFactors R T) E
  exact (((nativeBoundedBelowGlobalSectionsFunctor R T) ⋙ E).map_isZero
    (plus_zero C h)).of_iso (e.app C)

theorem hyper_finite (C : CochainComplex.Plus (ModuleSheaf R T))
    (h : IsZero C.obj) (n : ℤ) :
    Module.Finite R ((hypercohomologyComparisonFunctor T R n).obj C) := by
  letI := ModuleCat.subsingleton_of_isZero (hyper_zero C h n)
  infer_instance

theorem differential_strict (C : NativeFilteredCochain ℂ) (h : IsZero C.complex) :
    C.DifferentialStrict := by
  intro n p
  letI : Subsingleton (C.complex.X (n+1)) := ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.eval (ModuleCat ℂ) (.up ℤ) (n+1)).map_isZero h)
  letI : Subsingleton (Submodule ℂ (C.complex.X (n+1))) :=
    (Submodule.subsingleton_iff ℂ).mpr inferInstance
  change ((C.filtration n).step p).map (C.complex.d n (n+1)).hom =
    LinearMap.range (C.complex.d n (n+1)).hom ⊓ (C.filtration (n+1)).step p
  exact Subsingleton.elim _ _

theorem godement_zero (C : SingleFilteredSheafComplex (X := T))
    (h : IsZero C.source.obj) : IsZero C.godementNative.complex := by
  letI : (moduleSectionsComplexFunctor (K := ℂ) (X := T)).PreservesZeroMorphisms := by
    dsimp only [moduleSectionsComplexFunctor]
    infer_instance
  change IsZero (moduleSectionsComplexFunctor.obj
    ((MixedHodge.NativeGodement.totalResolutionFunctor ℂ T).obj C.source.obj))
  exact moduleSectionsComplexFunctor.map_isZero
    ((MixedHodge.NativeGodement.totalResolutionFunctor ℂ T).map_isZero h)

theorem pure_of_subsingleton {V : Type} [AddCommGroup V] [Module ℝ V]
    [Subsingleton V] (k : ℤ)
    (F : DecreasingFiltration ℂ (RealComplexification.Carrier V)) :
    IsRealPure k F := by
  intro p
  have h₁ : F.step p = ⊥ := Subsingleton.elim _ _
  have h₂ : RealComplexification.conjSubmodule (F.step (k-p+1)) = ⊤ :=
    Subsingleton.elim _ _
  rw [h₁,h₂]
  exact isCompl_bot_top

theorem augmented_iso (f : R →+* S) (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R T)}
    {D : CochainComplex.Plus (ModuleSheaf S T)}
    (p : SourceLinearSheafComparison T f C D) (hp : p.IsPseudoIso)
    (hD : IsZero D.obj) :
    IsIso (sourceLinearSheafAugmentedMorphism T f hf p) := by
  letI : (extendComplex T f).PreservesZeroMorphisms := by
    dsimp only [extendComplex]
    infer_instance
  letI : IsIso (plusCounit T f D) := by
    let hE := (extendComplex T f).map_isZero (restrict_zero f hD)
    refine ⟨⟨0, ?_, ?_⟩⟩
    · apply ObjectProperty.hom_ext
      exact hE.eq_of_src _ _
    · apply ObjectProperty.hom_ext
      exact hD.eq_of_src _ _
  let q := p.map (extendPlusFunctor T f) (extendPlusFunctor_quasiIso T f hf)
  have hq : q.IsPseudoIso := extendPlusFunctor_quasiIso T f hf p.first hp
  letI := q.isIso_realize hq (CochainComplex.Plus.quasiIso (ModuleSheaf S T)).Q
    (plusLocalization_inverts T S)
  unfold sourceLinearSheafAugmentedMorphism
  infer_instance

theorem mate_iso (f : R →+* S) (hf : f.Flat)
    {C : CochainComplex.Plus (ModuleSheaf R T)}
    {D : CochainComplex.Plus (ModuleSheaf S T)}
    (p : SourceLinearSheafComparison T f C D)
    (hC : IsZero C.obj) (hD : IsZero D.obj) (n : ℤ) :
    IsIso (sourceLinearSheafHypercohomologyMate T f hf p n) := by
  exact isIso_of_source_target_iso_zero _
    ((ModuleCat.extendScalars f).map_isZero (hyper_zero C hC n)).isoZero
    (hyper_zero D hD n).isoZero

end CodexAIGC.ZeroSheafConsequences
