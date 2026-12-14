import CodexAIGCPetersSteenbrinkCh04Sec03PullbackData20261130

/-! The existing filtered-pushforward maps and functor data, separated
from the later quasi-isomorphism theorem to keep the dependency graph acyclic.
Declaration bodies are retained from the accepted 2026-11-29 source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush

open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.NativeSheafFilteredComplexData
open ExactFunctorFiltrations
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

/-- Apply the same resolved functor to the actual ambient map and each
original weight-step map, using the canonical image identifications. -/
def map {C D : BoundedFiltered R S} (u : C ⟶ D) :
    derivedFilteredPush R f C ⟶ derivedFilteredPush R f D where
  chainMap := (godementDerivedPushFunctor R f).map u.chainMap
  weightMap m :=
    (mappedSubobjectIso (godementDerivedPushFunctor R f) (C.weight.step m)).hom ≫
      (godementDerivedPushFunctor R f).map (u.weightMap m) ≫
      (mappedSubobjectIso (godementDerivedPushFunctor R f) (D.weight.step m)).inv
  comm m := by
    dsimp only [derivedFilteredPush]
    simp only [Category.assoc, mappedSubobjectIso_inv_arrow]
    rw [← Functor.map_comp, u.comm, Functor.map_comp,
      ← Category.assoc, mappedSubobjectIso_hom_arrow]

@[simp] theorem map_chainMap {C D : BoundedFiltered R S} (u : C ⟶ D) :
    (map R f u).chainMap = (godementDerivedPushFunctor R f).map u.chainMap := rfl

/-- The functor extends the pre-existing object construction exactly. -/
def functor : BoundedFiltered R S ⥤ BoundedFiltered R T where
  obj C := derivedFilteredPush R f C
  map u := map R f u
  map_id C := by
    apply WeightedMap.ext
    exact (godementDerivedPushFunctor R f).map_id C.complex
  map_comp u v := by
    apply WeightedMap.ext
    exact (godementDerivedPushFunctor R f).map_comp u.chainMap v.chainMap

@[simp] theorem functor_obj (C : BoundedFiltered R S) :
    (functor R f).obj C = derivedFilteredPush R f C := rfl

/-- The actual resolved weight step is canonically identified with the
derived-pushforward model of the original step. -/
def weightStepIso (C : BoundedFiltered R S) (m : ℤ) :
    ((derivedFilteredPush R f C).weight.step m : Complex R T) ≅
      (godementDerivedPushFunctor R f).obj (C.weight.step m : Complex R S) :=
  mappedSubobjectIso (godementDerivedPushFunctor R f) (C.weight.step m)

/-- The step comparison is fixed by the original inclusion. -/
@[reassoc] theorem weightStepIso_hom_arrow (C : BoundedFiltered R S) (m : ℤ) :
    (weightStepIso R f C m).hom ≫
        (godementDerivedPushFunctor R f).map (C.weight.step m).arrow =
      ((derivedFilteredPush R f C).weight.step m).arrow :=
  mappedSubobjectIso_hom_arrow (godementDerivedPushFunctor R f) (C.weight.step m)

/-- Naturality on every original weight step, before any associated-graded
or quasi-isomorphism claim. -/
@[reassoc] theorem map_weightStep {C D : BoundedFiltered R S}
    (u : C ⟶ D) (m : ℤ) :
    (map R f u).weightMap m ≫ (weightStepIso R f D m).hom =
      (weightStepIso R f C m).hom ≫
        (godementDerivedPushFunctor R f).map (u.weightMap m) := by
  simp only [map, weightStepIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.DerivedFilteredPush
