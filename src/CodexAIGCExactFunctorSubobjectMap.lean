import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.CategoryTheory.Functor.EpiMono

/-! Prepared: actual subobjects and their inclusion morphisms can be
mapped by an actual mono-preserving functor. The selected subobject
representatives have a genuine natural inclusion comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {C D : Type*} [Category* C] [Category* D]
  (F : C ⥤ D) [F.PreservesMonomorphisms] {A : C}

def mappedSubobject (P : Subobject A) : Subobject (F.obj A) :=
  Subobject.mk (F.map P.arrow)

def mappedSubobjectIso (P : Subobject A) :
    (mappedSubobject F P : D) ≅ F.obj (P : C) :=
  Subobject.underlyingIso (F.map P.arrow)

theorem mappedSubobject_monotone : Monotone (mappedSubobject F (A := A)) := by
  intro P Q h
  exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE P Q h))
    (by rw [← CategoryTheory.Functor.map_comp,Subobject.ofLE_arrow])

@[reassoc]
lemma mappedSubobjectIso_hom_arrow (P : Subobject A) :
    (mappedSubobjectIso F P).hom ≫ F.map P.arrow = (mappedSubobject F P).arrow :=
  Subobject.underlyingIso_hom_comp_eq_mk _

@[reassoc]
lemma mappedSubobjectIso_inv_arrow (P : Subobject A) :
    (mappedSubobjectIso F P).inv ≫ (mappedSubobject F P).arrow = F.map P.arrow :=
  Subobject.underlyingIso_arrow _

@[reassoc]
lemma mappedSubobject_inclusion (P Q : Subobject A) (h : P ≤ Q) :
    Subobject.ofLE (mappedSubobject F P) (mappedSubobject F Q)
      (mappedSubobject_monotone F h) =
        (mappedSubobjectIso F P).hom ≫ F.map (Subobject.ofLE P Q h) ≫
          (mappedSubobjectIso F Q).inv := by
  apply (cancel_mono (mappedSubobject F Q).arrow).mp
  simp only [Subobject.ofLE_arrow,Category.assoc]
  rw [mappedSubobjectIso_inv_arrow,← CategoryTheory.Functor.map_comp,
    Subobject.ofLE_arrow,mappedSubobjectIso_hom_arrow]

end CodexAIGC.MixedHodge.ExactFunctorFiltrations
