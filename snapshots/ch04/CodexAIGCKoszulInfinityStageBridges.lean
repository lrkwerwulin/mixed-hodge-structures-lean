import CodexAIGCPetersSteenbrinkCh04GeneralFilteredComplexes
import CodexAIGCLogarithmicNegativeWeight
import CodexAIGCImageSubobjectStage


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.ImageStageQuasiIso

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.ExactFunctorFiltrations

private theorem extension_preservesMonomorphisms
    {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) : (extendComplex T f).PreservesMonomorphisms := by
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  letI : (extend T f).PreservesMonomorphisms := by infer_instance
  refine ⟨fun {K L} u hu => ?_⟩
  letI : Mono u := hu
  apply HomologicalComplex.mono_of_mono_f
  intro n
  letI : Mono (u.f n) :=
    inferInstanceAs (Mono ((eval (ModuleSheaf R T) (.up ℤ) n).map u))
  change Mono ((extend T f).map (u.f n))
  infer_instance

def imageLift {R : Type} [CommRing R] {T : TopCat}
    (C : GeneralFilteredComplex R T) (m : ℤ) {K : Complex R T} (k : K ⟶ C.complex)
    (hW : C.weight.step m = imageSubobject k) : K ⟶ (C.weight.step m : Complex R T) :=
  ImageSubobjectStage.lift (C.weight.step m) k hW

theorem imageLift_arrow {R : Type} [CommRing R] {T : TopCat}
    (C : GeneralFilteredComplex R T) (m : ℤ) {K : Complex R T} (k : K ⟶ C.complex)
    (hW : C.weight.step m = imageSubobject k) :
    imageLift C m k hW ≫ (C.weight.step m).arrow = k :=
  ImageSubobjectStage.lift_arrow (C.weight.step m) k hW

theorem imageLift_isIso {R : Type} [CommRing R] {T : TopCat}
    (C : GeneralFilteredComplex R T) (m : ℤ) {K : Complex R T} (k : K ⟶ C.complex) [Mono k]
    (hW : C.weight.step m = imageSubobject k) : IsIso (imageLift C m k hW) :=
  ImageSubobjectStage.lift_isIso (C.weight.step m) k hW

def stageMap {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) (m : ℤ)
    {K : Complex R T} (k : K ⟶ C.complex) (hW : C.weight.step m = imageSubobject k) :
    (extendComplex T f).obj K ⟶ ((generalExtended f hf C).weight.step m : Complex S T) := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := extension_preservesMonomorphisms f hf
  exact ImageSubobjectStage.map F (C.weight.step m) k hW
    (mappedSubobject F (C.weight.step m)) (mappedSubobjectIso F (C.weight.step m))

theorem stageMap_arrow {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) (m : ℤ)
    {K : Complex R T} (k : K ⟶ C.complex) (hW : C.weight.step m = imageSubobject k) :
    stageMap f hf C m k hW ≫ ((generalExtended f hf C).weight.step m).arrow =
      (extendComplex T f).map k := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := extension_preservesMonomorphisms f hf
  change ImageSubobjectStage.map F (C.weight.step m) k hW
      (mappedSubobject F (C.weight.step m)) (mappedSubobjectIso F (C.weight.step m)) ≫
    (mappedSubobject F (C.weight.step m)).arrow = F.map k
  exact ImageSubobjectStage.map_arrow F (C.weight.step m) k hW
    (mappedSubobject F (C.weight.step m)) (mappedSubobjectIso F (C.weight.step m))
    (mappedSubobjectIso_inv_arrow F (C.weight.step m))

theorem stageMap_isIso {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) (m : ℤ)
    {K : Complex R T} (k : K ⟶ C.complex) [Mono k] (hW : C.weight.step m = imageSubobject k) :
    IsIso (stageMap f hf C m k hW) := by
  letI := nativeFlatExtension_preservesHomology T f hf
  letI := nativeFlatExtension_preservesFiniteLimits T f hf
  let F := extendComplex T f
  letI : F.PreservesMonomorphisms := extension_preservesMonomorphisms f hf
  change IsIso (ImageSubobjectStage.map F (C.weight.step m) k hW
    (mappedSubobject F (C.weight.step m)) (mappedSubobjectIso F (C.weight.step m)))
  exact ImageSubobjectStage.map_isIso F (C.weight.step m) k hW
    (mappedSubobject F (C.weight.step m)) (mappedSubobjectIso F (C.weight.step m))

/-- A finite monomorphic stage identifies the actual weight step in its
scalar-extended filtered colimit. The original comparison arrow is retained. -/
theorem weightMap_quasiIso {R S : Type} [CommRing R] [CommRing S] {T : TopCat}
    (f : R →+* S) (hf : f.Flat) (C : GeneralFilteredComplex R T) (E : GeneralFilteredComplex S T)
    (g : generalExtended f hf C ⟶ E) (m : ℤ) {K : Complex R T} (k : K ⟶ C.complex) [Mono k]
    (hW : C.weight.step m = imageSubobject k)
    (φ : (extendComplex T f).obj K ⟶ (E.weight.step m : Complex S T))
    (hφ : QuasiIso φ)
    (h : (extendComplex T f).map k ≫ g.chainMap = φ ≫ (E.weight.step m).arrow) :
    QuasiIso (g.weightMap m) := by
  have he : stageMap f hf C m k hW ≫ g.weightMap m = φ := by
    apply (cancel_mono (E.weight.step m).arrow).mp
    rw [Category.assoc,g.comm,← Category.assoc,stageMap_arrow,h]
  letI : QuasiIso φ := hφ
  letI : QuasiIso (stageMap f hf C m k hW ≫ g.weightMap m) := he.symm ▸ hφ
  letI : IsIso (stageMap f hf C m k hW) := stageMap_isIso f hf C m k hW
  exact quasiIso_of_comp_left (stageMap f hf C m k hW) (g.weightMap m)

end CodexAIGC.ImageStageQuasiIso

#print axioms CodexAIGC.ImageStageQuasiIso.stageMap_arrow
#print axioms CodexAIGC.ImageStageQuasiIso.weightMap_quasiIso


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

namespace CodexAIGC.LogWeightNegativeZero

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafFilteredComplexData

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

/-- Negative steps of the actual logarithmic weight complex vanish termwise. -/
theorem term_zero (m : ℤ) (hm : m < 0) (n : ℤ) :
    IsZero (((logWeight D).step m : Complex ℂ X.space).X n) :=
  (eval (ModuleSheaf ℂ X.space) (.up ℤ) n).map_isZero
    (LogarithmicNegativeWeight.step_zero D m hm)

end CodexAIGC.LogWeightNegativeZero

#print axioms CodexAIGC.LogWeightNegativeZero.term_zero
