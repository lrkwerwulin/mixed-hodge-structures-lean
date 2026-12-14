import CodexAIGCAssociatedLogUnits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
universe u v

namespace CodexAIGC.PreimageUnitsPullback

open AssociatedLogUnits

/-- Inverse image of the units is the actual categorical pullback. -/
theorem isPullback {M R : Type u} [CommMonoid M] [CommMonoid R]
    (alpha : M →* R) :
    IsPullback (left alpha) (right alpha) (CommMonCat.ofHom alpha)
      (CommMonCat.ofHom (Units.coeHom R)) := by
  have comm : left alpha ≫ CommMonCat.ofHom alpha =
      right alpha ≫ CommMonCat.ofHom (Units.coeHom R) := by
    ext m
    exact m.property.unit_spec.symm
  let lift (s : PullbackCone (CommMonCat.ofHom alpha)
      (CommMonCat.ofHom (Units.coeHom R))) : s.pt ⟶ CommMonCat.of (unitsPreimage alpha) :=
    CommMonCat.ofHom {
      toFun := fun x => ⟨s.fst x, by
        have hx := ConcreteCategory.congr_hom s.condition x
        change alpha (s.fst x) = ((s.snd x : Rˣ) : R) at hx
        change IsUnit (alpha (s.fst x))
        exact hx.symm ▸ (s.snd x).isUnit⟩
      map_one' := by apply Subtype.ext; exact map_one s.fst.hom
      map_mul' := by intros; apply Subtype.ext; exact map_mul s.fst.hom _ _ }
  apply IsPullback.of_isLimit
    (c := PullbackCone.mk (left alpha) (right alpha) comm)
  refine PullbackCone.IsLimit.mk comm lift ?_ ?_ ?_
  · intro s
    rfl
  · intro s
    ext x
    change ((lift s x).property.unit : R) = ((s.snd x : Rˣ) : R)
    rw [IsUnit.unit_spec]
    exact ConcreteCategory.congr_hom s.condition x
  · intro s m hm hn
    ext x
    exact ConcreteCategory.congr_hom hm x

/-- Comparing with a pullback whose second leg is the identity makes the
second leg of any other pullback an isomorphism. -/
theorem isIso_snd_of_identity_pullback {E : Type u} [Category.{v} E]
    {P X Y Z : E} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback fst snd f g) (i : Y ⟶ X)
    (hi : IsPullback i (𝟙 Y) f g) : IsIso snd := by
  let e : P ≅ Y := h.isoIsPullback X Y hi
  have he : e.hom = snd := by
    simpa only [Category.comp_id] using h.isoIsPullback_hom_snd X Y hi
  rw [← he]
  infer_instance

end CodexAIGC.PreimageUnitsPullback

#print axioms CodexAIGC.PreimageUnitsPullback.isPullback
#print axioms CodexAIGC.PreimageUnitsPullback.isIso_snd_of_identity_pullback
