import CodexAIGCComparisonChains

/-! Change the endpoint of a comparison by an actual isomorphism,
without inserting a new vertex in its shape. In particular a direct
comparison remains direct. -/

noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
variable [W.RespectsIso]

namespace Chain

def retargetIso {Y Z : C} (e : Y ≅ Z) :
    {s : Shape} → {X : C} → (c : Chain W s X Y) → s ≠ .nil → Chain W s X Z
  | _, _, .nil _, h => False.elim (h rfl)
  | _, _, .forward f hf (.nil _), _ =>
      .forward (f ≫ e.hom) (MorphismProperty.RespectsIso.postcomp W e.hom f hf) (.nil Z)
  | _, _, .backward f hf (.nil _), _ =>
      .backward (e.inv ≫ f) (MorphismProperty.RespectsIso.precomp W e.inv f hf) (.nil Z)
  | _, _, .forward f hf (.forward g hg t), _ =>
      .forward f hf (retargetIso e (.forward g hg t) (by intro h; cases h))
  | _, _, .forward f hf (.backward g hg t), _ =>
      .forward f hf (retargetIso e (.backward g hg t) (by intro h; cases h))
  | _, _, .backward f hf (.forward g hg t), _ =>
      .backward f hf (retargetIso e (.forward g hg t) (by intro h; cases h))
  | _, _, .backward f hf (.backward g hg t), _ =>
      .backward f hf (retargetIso e (.backward g hg t) (by intro h; cases h))

theorem toIso_retargetIso {D : Type*} [Category D]
    (F : C ⥤ D) (hF : W.IsInvertedBy F) {s : Shape} {X Y Z : C}
    (c : Chain W s X Y) (h : s ≠ .nil) (e : Y ≅ Z) :
    ((c.retargetIso e h).toIso F hF).hom = (c.toIso F hF).hom ≫ F.map e.hom := by
  sorry

end Chain
namespace PseudoMorphism

def retargetIso {X Y Z : C} (p : PseudoMorphism W X Y) (e : Y ≅ Z) :
    PseudoMorphism W X Z :=
  match hs : p.shape with
  | .nil => by
      cases p with
      | mk M f s c =>
          dsimp at hs
          subst s
          cases c
          exact .direct (f ≫ e.hom)
  | .forward _ => ⟨p.intermediate, p.first, p.shape,
      p.tail.retargetIso e (by rw [hs]; intro h; cases h)⟩
  | .backward _ => ⟨p.intermediate, p.first, p.shape,
      p.tail.retargetIso e (by rw [hs]; intro h; cases h)⟩

@[simp] theorem retargetIso_shape {X Y Z : C} (p : PseudoMorphism W X Y) (e : Y ≅ Z) :
    (p.retargetIso e).shape = p.shape := by
  cases p with
  | mk M f s c =>
      cases s <;> simp only [retargetIso]
      cases c
      rfl

theorem realize_retargetIso {D : Type*} [Category D] {X Y Z : C}
    (p : PseudoMorphism W X Y) (e : Y ≅ Z) (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    (p.retargetIso e).realize F hF = p.realize F hF ≫ F.map e.hom := by
  sorry

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
