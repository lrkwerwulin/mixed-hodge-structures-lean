import CodexAIGCSubquotientHodgeStepOrderBounds

/-! Prepared, unverified: an actual exact evaluation transports extreme
Hodge steps through the true subquotient image; this supplies degree bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.MixedHodge.ExactFunctorFiltrations
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (E : A ⥤ B) [E.Additive] [E.PreservesHomology] [E.PreservesMonomorphisms] {C : A}

lemma mappedSubquotientHodgeStep_arrow_isIso (P Q H : Subobject C) (h : P ≤ Q)
    [IsIso (E.map H.arrow)] : IsIso (E.map (subquotientHodgeStep P Q H h).arrow) := by
  have hh : mappedSubobject E H = ⊤ := Subobject.mk_eq_top_of_isIso _
  have ht := mappedSubquotientHodgeStep E P Q H h
  rw [hh, subquotientHodgeStep_top, Subobject.map_top,
    Subobject.mk_eq_top_of_isIso] at ht
  exact (Subobject.isIso_iff_mk_eq_top _).mpr ht.symm

lemma mappedSubquotientHodgeStep_isZero (P Q H : Subobject C) (h : P ≤ Q)
    (hz : IsZero (E.obj (H : A))) : IsZero (E.obj (subquotientHodgeStep P Q H h : A)) := by
  have hh : mappedSubobject E H = ⊥ :=
    (Subobject.mk_eq_bot_iff_zero).mpr (hz.eq_of_src _ _)
  have ht := mappedSubquotientHodgeStep E P Q H h
  rw [hh, subquotientHodgeStep_bot, Subobject.map_bot] at ht
  have hb : IsZero ((mappedSubobject E (subquotientHodgeStep P Q H h) : Subobject _) : B) := by
    rw [← ht]
    exact IsZero.of_iso (isZero_zero B) Subobject.botCoeIsoZero
  exact IsZero.of_iso hb (mappedSubobjectIso E (subquotientHodgeStep P Q H h)).symm

end CodexAIGC.MixedHodge.ExactFunctorFiltrations