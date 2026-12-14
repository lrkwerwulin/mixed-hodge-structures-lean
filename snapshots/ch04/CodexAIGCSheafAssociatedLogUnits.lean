import CodexAIGCLogificationSheafPushout
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u v

namespace CodexAIGC.SheafAssociatedLogUnits

variable {T : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology T) CommMonCat.{v}]

local instance sheafPushouts :
    HasPushouts (TopCat.Sheaf CommMonCat.{v} T) := by
  letI : HasPushouts CommMonCat.{v} := CommMonoidPushouts.hasPushouts
  change HasPushouts (CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommMonCat.{v})
  infer_instance

variable {A B C D : TopCat.Sheaf CommMonCat.{v} T}
  (f : A ⟶ B) (g : A ⟶ C)

@[reassoc] theorem inl_to_comparison :
    pushout.inl f.hom g.hom ≫
        toSheafify (Opens.grothendieckTopology T) (pushout f.hom g.hom) ≫
        (LogificationSheafPushout.comparisonIso f g).hom.hom =
      (pushout.inl f g).hom := by
  rw [← Category.assoc, ← LogificationSheafPushout.inl_underlying f g]
  exact congrArg (fun k => k.hom) (LogificationSheafPushout.inl_comparison f g)

@[reassoc] theorem inr_to_comparison :
    pushout.inr f.hom g.hom ≫
        toSheafify (Opens.grothendieckTopology T) (pushout f.hom g.hom) ≫
        (LogificationSheafPushout.comparisonIso f g).hom.hom =
      (pushout.inr f g).hom := by
  rw [← Category.assoc, ← LogificationSheafPushout.inr_underlying f g]
  exact congrArg (fun k => k.hom) (LogificationSheafPushout.inr_comparison f g)

theorem unit_inv (P : TopCat.Sheaf CommMonCat.{v} T) :
    toSheafify (Opens.grothendieckTopology T) P.obj ≫ (sheafificationIso P).inv.hom =
      𝟙 P.obj := by
  exact congrArg (fun k => k.hom) (sheafificationIso P).hom_inv_id

theorem comparison_desc (a : B ⟶ D) (b : C ⟶ D) (h : f ≫ a = g ≫ b) :
    toSheafify (Opens.grothendieckTopology T) (pushout f.hom g.hom) ≫
        (LogificationSheafPushout.comparisonIso f g).hom.hom ≫
        (pushout.desc a b h).hom =
      pushout.desc a.hom b.hom (congrArg (fun k => k.hom) h) := by
  apply pushout.hom_ext
  · rw [inl_to_comparison_assoc f g]
    change (pushout.inl f g ≫ pushout.desc a b h).hom = _
    rw [pushout.inl_desc, pushout.inl_desc]
  · rw [inr_to_comparison_assoc f g]
    change (pushout.inr f g ≫ pushout.desc a b h).hom = _
    rw [pushout.inr_desc, pushout.inr_desc]

/-- Left-exact sheafification transports the units pullback of the actual
underlying presheaf pushout to the actual chosen sheaf pushout. -/
theorem isPullback_of_presheaf (a : B ⟶ D) (b : C ⟶ D) (h : f ≫ a = g ≫ b)
    (hp : IsPullback (pushout.inr f.hom g.hom) (𝟙 C.obj)
      (pushout.desc a.hom b.hom (congrArg (fun k => k.hom) h)) b.hom) :
    IsPullback (pushout.inr f g) (𝟙 C) (pushout.desc a b h) b := by
  let S := presheafToSheaf (Opens.grothendieckTopology T) CommMonCat.{v}
  have hs := hp.map S
  refine hs.of_iso (sheafificationIso C).symm
    (LogificationSheafPushout.comparisonIso f g) (sheafificationIso C).symm
    (sheafificationIso D).symm ?_ ?_ ?_ ?_
  · apply Sheaf.hom_ext
    apply sheafify_hom_ext _ _ _ (pushout f g).property
    change toSheafify _ C.obj ≫
        sheafifyMap _ (pushout.inr f.hom g.hom) ≫
        (LogificationSheafPushout.comparisonIso f g).hom.hom =
      toSheafify _ C.obj ≫ (sheafificationIso C).inv.hom ≫ (pushout.inr f g).hom
    rw [← toSheafify_naturality_assoc, inr_to_comparison f g,
      ← Category.assoc, unit_inv, Category.id_comp]
  · simp [S]
  · apply Sheaf.hom_ext
    apply sheafify_hom_ext _ _ _ D.property
    change toSheafify _ (pushout f.hom g.hom) ≫
        sheafifyMap _ (pushout.desc a.hom b.hom (congrArg (fun k => k.hom) h)) ≫
        (sheafificationIso D).inv.hom =
      toSheafify _ (pushout f.hom g.hom) ≫
        (LogificationSheafPushout.comparisonIso f g).hom.hom ≫
        (pushout.desc a b h).hom
    rw [← toSheafify_naturality_assoc, unit_inv, Category.comp_id, comparison_desc f g a b h]
  · apply Sheaf.hom_ext
    apply sheafify_hom_ext _ _ _ D.property
    change toSheafify _ C.obj ≫ sheafifyMap _ b.hom ≫ (sheafificationIso D).inv.hom =
      toSheafify _ C.obj ≫ (sheafificationIso C).inv.hom ≫ b.hom
    rw [← toSheafify_naturality_assoc, unit_inv, Category.comp_id,
      ← Category.assoc, unit_inv, Category.id_comp]

end CodexAIGC.SheafAssociatedLogUnits

#print axioms CodexAIGC.SheafAssociatedLogUnits.isPullback_of_presheaf
