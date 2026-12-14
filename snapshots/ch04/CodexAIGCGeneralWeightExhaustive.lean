import CodexAIGCPetersSteenbrinkCh04GeneralFilteredComplexes
import CodexAIGCFilteredColimitStageHomology
import CodexAIGCExhaustiveSheafFilteredQuasiIso

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.GeneralWeightExhaustive

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04 ExactFunctorFiltrations

/-- A directed union of subobjects that already contains the full object
at one stage has its stated ambient object as its actual colimit. -/
def isColimit_of_mono_of_iso_component {A : Type*} [Category* A] [Balanced A]
    (F : ℤ ⥤ A) (c : Cocone F) (hm : ∀ a, Mono (c.ι.app a))
    (a : ℤ) (ha : IsIso (c.ι.app a)) : IsColimit c := by
  letI (b : ℤ) : Mono (c.ι.app b) := hm b
  letI : IsIso (c.ι.app a) := ha
  have hu (b : ℤ) : IsIso (c.ι.app (max a b)) := by
    have h : F.map (homOfLE (le_max_left a b)) ≫ c.ι.app (max a b) = c.ι.app a :=
      c.w (homOfLE (le_max_left a b))
    letI : Epi (c.ι.app (max a b)) := epi_of_epi_fac h
    exact isIso_of_mono_of_epi _
  let d (s : Cocone F) : c.pt ⟶ s.pt := inv (c.ι.app a) ≫ s.ι.app a
  have hd (s : Cocone F) (b : ℤ) :
      d s = inv (c.ι.app (max a b)) ≫ s.ι.app (max a b) := by
    letI := hu b
    apply (cancel_epi (c.ι.app a)).mp
    dsimp only [d]
    rw [IsIso.hom_inv_id_assoc, ← c.w (homOfLE (le_max_left a b)),
      Category.assoc, IsIso.hom_inv_id_assoc, s.w]
  refine ⟨d, ?_, ?_⟩
  · intro s b
    letI := hu b
    rw [hd s b, ← c.w (homOfLE (le_max_right a b)), Category.assoc,
      IsIso.hom_inv_id_assoc, s.w]
  · intro s m h
    apply (cancel_epi (c.ι.app a)).mp
    dsimp only [d]
    rw [h a, IsIso.hom_inv_id_assoc]

theorem native_exhaustive {R : Type} [CommRing R] {T : TopCat}
    (C : BoundedFiltered R T) :
    ((nativeGeneralFilteredFunctor R T).obj C).weight.Exhaustive := by
  let W := ((nativeGeneralFilteredFunctor R T).obj C).weight
  refine ⟨HomologicalComplex.isColimitOfEval W.diagram W.cocone (fun n => ?_)⟩
  let E := eval (ModuleSheaf R T) (.up ℤ) n
  let a := Classical.choose (C.weight.degree_upper n)
  have ha := Classical.choose_spec (C.weight.degree_upper n)
  exact isColimit_of_mono_of_iso_component (W.diagram ⋙ E) (E.mapCocone W.cocone)
    (fun b => by change Mono (E.map (W.step b).arrow); infer_instance) a ha

theorem native_lower {R : Type} [CommRing R] {T : TopCat}
    (C : BoundedFiltered R T) :
    ExhaustiveSheafFilteredQuasiIso.LowerBounded R T
      ((nativeGeneralFilteredFunctor R T).obj C).weight := C.weight.degree_lower

theorem extended_exhaustive {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T)
    (he : C.weight.Exhaustive) : (generalExtended f hf C).weight.Exhaustive := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := by dsimp only [F,extendComplex]; infer_instance
  letI : (extend T f).IsLeftAdjoint := (adjunction T f).isLeftAdjoint
  letI : PreservesColimit C.weight.diagram F :=
    FilteredColimitStageHomology.preservesColimit_onComplexes C.weight.diagram (extend T f)
  let W := (generalExtended f hf C).weight
  have hv (a : ℤ) : (mappedSubobjectIso F (C.weight.step a)).inv ≫
      (W.step a).arrow = F.map (C.weight.step a).arrow := by
    change (mappedSubobjectIso F (C.weight.step a)).inv ≫
      (mappedSubobject F (C.weight.step a)).arrow = _
    exact mappedSubobjectIso_inv_arrow F (C.weight.step a)
  let e : C.weight.diagram ⋙ F ≅ W.diagram :=
    NatIso.ofComponents (fun a => (mappedSubobjectIso F (C.weight.step a)).symm) (by
      intro a b u
      apply (cancel_mono (W.step b).arrow).mp
      change (F.map (C.weight.diagram.map u) ≫
          (mappedSubobjectIso F (C.weight.step b)).inv) ≫ (W.step b).arrow = _
      have hC := C.weight.cocone.w u
      change C.weight.diagram.map u ≫ (C.weight.step b).arrow = (C.weight.step a).arrow at hC
      have hW := W.cocone.w u
      change W.diagram.map u ≫ (W.step b).arrow = (W.step a).arrow at hW
      change (F.map (C.weight.diagram.map u) ≫
          (mappedSubobjectIso F (C.weight.step b)).inv) ≫ (W.step b).arrow =
        ((mappedSubobjectIso F (C.weight.step a)).inv ≫ W.diagram.map u) ≫ (W.step b).arrow
      rw [Category.assoc, hv b, ← F.map_comp, hC, Category.assoc, hW, hv a])
  obtain ⟨hc⟩ := he
  have hcF := isColimitOfPreserves F hc
  let c := (Cocone.precompose e.hom).obj W.cocone
  let i : F.mapCocone C.weight.cocone ≅ c := Cocone.ext (Iso.refl _) (fun a => by
    change F.map (C.weight.step a).arrow ≫ 𝟙 _ =
      (mappedSubobjectIso F (C.weight.step a)).inv ≫ (W.step a).arrow
    simpa only [Category.comp_id] using (hv a).symm)
  exact ⟨(IsColimit.precomposeHomEquiv e W.cocone) (hcF.ofIsoColimit i)⟩

theorem extended_lower {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T)
    (hl : ExhaustiveSheafFilteredQuasiIso.LowerBounded R T C.weight) :
    ExhaustiveSheafFilteredQuasiIso.LowerBounded S T (generalExtended f hf C).weight := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := by dsimp only [F,extendComplex]; infer_instance
  intro n
  obtain ⟨a,ha⟩ := hl n
  refine ⟨a, ?_⟩
  exact ((extend T f).map_isZero ha).of_iso
    ((eval (ModuleSheaf S T) (.up ℤ) n).mapIso (mappedSubobjectIso F (C.weight.step a)))

theorem extended_term_zero {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) (m n : ℤ)
    (hz : IsZero ((C.weight.step m : Complex R T).X n)) :
    IsZero (((generalExtended f hf C).weight.step m : Complex S T).X n) := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := by dsimp only [F,extendComplex]; infer_instance
  exact ((extend T f).map_isZero hz).of_iso
    ((eval (ModuleSheaf S T) (.up ℤ) n).mapIso (mappedSubobjectIso F (C.weight.step m)))

end CodexAIGC.GeneralWeightExhaustive

#print axioms CodexAIGC.GeneralWeightExhaustive.native_exhaustive
#print axioms CodexAIGC.GeneralWeightExhaustive.extended_exhaustive
#print axioms CodexAIGC.GeneralWeightExhaustive.extended_lower
#print axioms CodexAIGC.GeneralWeightExhaustive.extended_term_zero
