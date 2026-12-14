import CodexAIGCAssociatedLogUnits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.Algebra.Category.MonCat.Limits
import Mathlib.Algebra.Category.Grp.Adjunctions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CodexAIGC.PresheafAssociatedLogUnits

open AssociatedLogUnits

/-- The algebraic units pullback is independent of the chosen pushout model. -/
theorem units_isPullback_of_isColimit {M R : Type u} [CommMonoid M] [CommMonoid R]
    (alpha : M →* R) (s : PushoutCocone (left alpha) (right alpha))
    (hs : IsColimit s) (a : s.pt ⟶ CommMonCat.of R)
    (hl : s.inl ≫ a = CommMonCat.ofHom alpha)
    (hr : s.inr ≫ a = CommMonCat.ofHom (Units.coeHom R)) :
    IsPullback s.inr (𝟙 (CommMonCat.of Rˣ)) a
      (CommMonCat.ofHom (Units.coeHom R)) := by
  let e : CommMonCat.of (associatedMonoid alpha) ≅ s.pt :=
    (CommMonoidPushouts.isColimit (left alpha) (right alpha)).coconePointUniqueUpToIso hs
  have el : CommMonoidPushouts.inl (left alpha) (right alpha) ≫ e.hom = s.inl :=
    (CommMonoidPushouts.isColimit (left alpha) (right alpha)).fac s WalkingSpan.left
  have er : CommMonCat.ofHom (unitInclusion alpha) ≫ e.hom = s.inr :=
    (CommMonoidPushouts.isColimit (left alpha) (right alpha)).fac s WalkingSpan.right
  have ea : CommMonCat.ofHom (associatedAlpha alpha) = e.hom ≫ a := by
    apply PushoutCocone.IsColimit.hom_ext
      (CommMonoidPushouts.isColimit (left alpha) (right alpha))
    · change CommMonoidPushouts.inl (left alpha) (right alpha) ≫
          CommMonCat.ofHom (associatedAlpha alpha) =
        CommMonoidPushouts.inl (left alpha) (right alpha) ≫ e.hom ≫ a
      rw [← Category.assoc, el, hl]
      exact CommMonoidPushouts.inl_desc (left alpha) (right alpha) (alphaCocone alpha)
    · change CommMonCat.ofHom (unitInclusion alpha) ≫
          CommMonCat.ofHom (associatedAlpha alpha) =
        CommMonCat.ofHom (unitInclusion alpha) ≫ e.hom ≫ a
      rw [← Category.assoc, er, hr]
      exact CommMonoidPushouts.inr_desc (left alpha) (right alpha) (alphaCocone alpha)
  exact (AssociatedLogUnits.units_isPullback alpha).of_iso
    (Iso.refl _) e (Iso.refl _) (Iso.refl _)
    (by simpa using er) (by simp) (by simpa using ea) (by simp)

section Presheaves

variable {J : Type v} [Category.{w} J] {F R : J ⥤ CommMonCat.{u}}

/-- The presheaf of units of a commutative monoid presheaf. -/
def unitsPresheaf (R : J ⥤ CommMonCat.{u}) : J ⥤ CommMonCat.{u} :=
  R ⋙ CommMonCat.units ⋙ forget₂ CommGrpCat CommMonCat

def unitsInclusion (R : J ⥤ CommMonCat.{u}) : unitsPresheaf R ⟶ R where
  app X := CommMonCat.ofHom (Units.coeHom (R.obj X))
  naturality := by intros; rfl

/-- The inverse image of the units is formed sectionwise with its actual restriction maps. -/
def preimage (alpha : F ⟶ R) : J ⥤ CommMonCat.{u} where
  obj X := CommMonCat.of (unitsPreimage (alpha.app X).hom)
  map {X Y} i := CommMonCat.ofHom {
    toFun := fun m => ⟨(F.map i) m.val, by
      change IsUnit ((alpha.app Y) ((F.map i) m.val))
      have hi := ConcreteCategory.congr_hom (alpha.naturality i) m.val
      exact hi.symm ▸ m.property.map (R.map i).hom⟩
    map_one' := by apply Subtype.ext; exact map_one (F.map i).hom
    map_mul' := by intros; apply Subtype.ext; exact map_mul (F.map i).hom _ _ }
  map_id := by
    intro X
    ext m
    exact ConcreteCategory.congr_hom (F.map_id X) m.val
  map_comp := by
    intro X Y Z i j
    ext m
    exact ConcreteCategory.congr_hom (F.map_comp i j) m.val

def inclusion (alpha : F ⟶ R) : preimage alpha ⟶ F where
  app X := left (alpha.app X).hom
  naturality := by intros; rfl

def comparison (alpha : F ⟶ R) : preimage alpha ⟶ unitsPresheaf R where
  app X := right (alpha.app X).hom
  naturality := by
    intro X Y i
    ext m
    apply Units.ext
    change (unitsMap (alpha.app Y).hom ((preimage alpha).map i m)).val =
      ((Units.map (R.map i).hom) (unitsMap (alpha.app X).hom m)).val
    simp only [unitsMap, MonoidHom.coe_mk, OneHom.coe_mk, IsUnit.unit_spec, Units.coe_map]
    exact ConcreteCategory.congr_hom (alpha.naturality i) m.val

theorem square (alpha : F ⟶ R) :
    inclusion alpha ≫ alpha = comparison alpha ≫ unitsInclusion R := by
  ext X m
  exact m.property.unit_spec.symm

/-- The chosen categorical pushout of the actual presheaf units diagram. -/
abbrev associatedPresheaf (alpha : F ⟶ R) : J ⥤ CommMonCat.{u} :=
  pushout (inclusion alpha) (comparison alpha)

def associatedAlpha (alpha : F ⟶ R) : associatedPresheaf alpha ⟶ R :=
  pushout.desc alpha (unitsInclusion R) (square alpha)

/-- The units square of the actual chosen presheaf pushout is a pullback. -/
theorem units_isPullback (alpha : F ⟶ R) :
    IsPullback (pushout.inr (inclusion alpha) (comparison alpha))
      (𝟙 (unitsPresheaf R)) (associatedAlpha alpha) (unitsInclusion R) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  let h := (IsPushout.of_hasPushout (inclusion alpha) (comparison alpha)).app X
  exact units_isPullback_of_isColimit (alpha.app X).hom h.cocone h.isColimit
    ((associatedAlpha alpha).app X)
    (by
      change ((pushout.inl (inclusion alpha) (comparison alpha)) ≫ associatedAlpha alpha).app X = _
      rw [associatedAlpha, pushout.inl_desc]
      rfl)
    (by
      change ((pushout.inr (inclusion alpha) (comparison alpha)) ≫ associatedAlpha alpha).app X = _
      rw [associatedAlpha, pushout.inr_desc]
      rfl)

end Presheaves

end CodexAIGC.PresheafAssociatedLogUnits

#print axioms CodexAIGC.PresheafAssociatedLogUnits.units_isPullback_of_isColimit
#print axioms CodexAIGC.PresheafAssociatedLogUnits.units_isPullback
