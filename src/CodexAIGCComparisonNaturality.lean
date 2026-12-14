import CodexAIGCComparisonChainMorphisms

/-! Commuting component diagrams give commuting realized morphisms,
including the inverse arrows in the comparison chain. -/
noncomputable section
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {W : MorphismProperty C} (F : C ⥤ D) (hF : W.IsInvertedBy F)

namespace Chain
theorem toIso_castShape {s s' : Shape} {X Y : C} (h : s=s') (c : Chain W s X Y) :
    (c.castShape h).toIso F hF = c.toIso F hF := by
  cases h
  rfl

theorem Hom.realize_square {s : Shape} {X Y X' Y' : C}
    {a : Chain W s X Y} {b : Chain W s X' Y'} {u : X ⟶ X'} {v : Y ⟶ Y'}
    (h : Hom W a b u v) : F.map u ≫ (b.toIso F hF).hom = (a.toIso F hF).hom ≫ F.map v := by
  induction h with
  | nil u => simp [toIso]
  | @forward s X M Y X' M' Y' f f' hf hf' tail tail' u v w square rest ih =>
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (F.map f') := hF f' hf'
    change F.map u ≫ (F.map f' ≫ (tail'.toIso F hF).hom) =
      (F.map f ≫ (tail.toIso F hF).hom) ≫ F.map v
    calc
      _ = F.map (u ≫ f') ≫ (tail'.toIso F hF).hom := by simp [Category.assoc]
      _ = F.map (f ≫ w) ≫ (tail'.toIso F hF).hom := by rw [square]
      _ = F.map f ≫ (F.map w ≫ (tail'.toIso F hF).hom) := by simp [Category.assoc]
      _ = F.map f ≫ ((tail.toIso F hF).hom ≫ F.map v) := by rw [ih]
      _ = _ := (Category.assoc _ _ _).symm
  | @backward s X M Y X' M' Y' f f' hf hf' tail tail' u v w square rest ih =>
    letI : IsIso (F.map f) := hF f hf
    letI : IsIso (F.map f') := hF f' hf'
    have hinv : F.map u ≫ inv (F.map f') = inv (F.map f) ≫ F.map w := by
      apply (cancel_epi (F.map f)).mp
      calc
        _ = F.map (f ≫ u) ≫ inv (F.map f') := by simp [Category.assoc]
        _ = F.map (w ≫ f') ≫ inv (F.map f') := by rw [← square]
        _ = F.map w := by simp
        _ = _ := by simp
    change F.map u ≫ (inv (F.map f') ≫ (tail'.toIso F hF).hom) =
      (inv (F.map f) ≫ (tail.toIso F hF).hom) ≫ F.map v
    calc
      _ = (F.map u ≫ inv (F.map f')) ≫ (tail'.toIso F hF).hom := (Category.assoc _ _ _).symm
      _ = (inv (F.map f) ≫ F.map w) ≫ (tail'.toIso F hF).hom := by rw [hinv]
      _ = inv (F.map f) ≫ ((tail.toIso F hF).hom ≫ F.map v) := by rw [Category.assoc,ih]
      _ = _ := (Category.assoc _ _ _).symm
end Chain

namespace PseudoMorphism
theorem Hom.realize_square {X Y X' Y' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'} (h : Hom p q) :
    F.map h.source ≫ q.realize F hF=p.realize F hF ≫ F.map h.target := by
  have ht := h.tail.realize_square F hF
  rw [Chain.toIso_castShape] at ht
  unfold realize
  calc
    _ = F.map (h.source ≫ q.first) ≫ (q.tail.toIso F hF).hom := by simp [Category.assoc]
    _ = F.map (p.first ≫ h.intermediate) ≫ (q.tail.toIso F hF).hom := by rw [h.first_square]
    _ = F.map p.first ≫ (F.map h.intermediate ≫ (q.tail.toIso F hF).hom) := by simp [Category.assoc]
    _ = F.map p.first ≫ ((p.tail.toIso F hF).hom ≫ F.map h.target) := by rw [ht]
    _ = _ := (Category.assoc _ _ _).symm
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
