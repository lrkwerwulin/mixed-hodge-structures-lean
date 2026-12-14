import CodexAIGCNativeSheafFilteredMorphismData

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.ZeroSheafFiltrations
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
variable (R : Type) [CommRing R] (T : TopCat)

def complex : Complex R T := HomologicalComplex.zero

theorem isZero : IsZero (complex R T) := HomologicalComplex.isZero_zero

theorem strictlyGE : (complex R T).IsStrictlyGE 0 := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro i hi
  exact (HomologicalComplex.eval (ModuleSheaf R T) (.up ℤ) i).map_isZero (isZero R T)

theorem top_term_zero (n : ℤ) :
    IsZero (((⊤ : Subobject (complex R T)) : Complex R T).X n) :=
  (HomologicalComplex.eval (ModuleSheaf R T) (.up ℤ) n).map_isZero
    (IsZero.of_mono (⊤ : Subobject (complex R T)).arrow (isZero R T))

theorem top_arrow_iso (n : ℤ) : IsIso ((⊤ : Subobject (complex R T)).arrow.f n) := by
  letI : IsIso (⊤ : Subobject (complex R T)).arrow := inferInstance
  exact (HomologicalComplex.eval (ModuleSheaf R T) (.up ℤ) n).map_isIso _

def weight : Increasing R T (complex R T) where
  step := fun _ => ⊤
  monotone := fun _ _ _ => le_refl _
  degree_lower := fun n => ⟨0,top_term_zero R T n⟩
  degree_upper := fun n => ⟨0,top_arrow_iso R T n⟩

def hodge : Decreasing R T (complex R T) where
  step := fun _ => ⊤
  antitone := fun _ _ _ => le_refl _
  degree_lower := fun n => ⟨0,top_arrow_iso R T n⟩
  degree_upper := fun n => ⟨0,top_term_zero R T n⟩

def filtered : BoundedFiltered R T where
  complex := complex R T
  boundedBelow := ⟨0,strictlyGE R T⟩
  weight := weight R T

def bifiltered : BoundedBifiltered R T where
  complex := complex R T
  boundedBelow := ⟨0,strictlyGE R T⟩
  weight := weight R T
  hodge := hodge R T

def zeroMap (C E : BoundedFiltered R T) : WeightedMap C E where
  chainMap := 0
  weightMap := fun _ => 0
  comm := by intros; simp

@[simp] theorem zeroMap_chainMap (C E : BoundedFiltered R T) :
    (zeroMap R T C E).chainMap = 0 := rfl

instance : HasZeroMorphisms (BoundedFiltered R T) where
  zero C E := ⟨zeroMap R T C E⟩
  comp_zero := by intros; apply WeightedMap.ext; change _ ≫ (0 : _ ⟶ _) = 0; simp
  zero_comp := by intros; apply WeightedMap.ext; change (0 : _ ⟶ _) ≫ _ = 0; simp

@[simp] theorem zero_chainMap (C E : BoundedFiltered R T) :
    (0 : C ⟶ E).chainMap = 0 := rfl

def zeroBifilteredMap (C E : BoundedBifiltered ℂ T) : BifilteredMap C E where
  weighted := zeroMap ℂ T _ _
  hodgeMap := fun _ => 0
  comm := by intros; simp [zeroMap]

end CodexAIGC.ZeroSheafFiltrations
