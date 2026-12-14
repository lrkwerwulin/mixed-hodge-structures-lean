import CodexAIGCComparisonChainMorphisms

/-! Composition of actual component diagrams between comparison zigzags.
Prepared source: not yet compiled. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
namespace Chain

theorem castShape_trans {s t r : Shape} {X Y : C}
    (e : s=t) (d : t=r) (c : Chain W s X Y) :
    (c.castShape e).castShape d = c.castShape (e.trans d) := by
  cases e
  cases d
  rfl

def Hom.castShape {s t : Shape} {X Y X' Y' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Hom W c d a b) (e : s=t) :
    Hom W (c.castShape e) (d.castShape e) a b := by
  cases e
  exact h

def Hom.comp {s : Shape} {X Y X' Y' X'' Y'' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {e : Chain W s X'' Y''}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} :
    Hom W c d a b → Hom W d e a' b' → Hom W c e (a ≫ a') (b ≫ b')
  | .nil a, .nil a' => .nil (a ≫ a')
  | .forward hs ht, .forward gs gt => .forward (by
      simp only [Category.assoc]
      rw [gs, ← Category.assoc, hs]
      simp only [Category.assoc]) (ht.comp gt)
  | .backward hs ht, .backward gs gt => .backward (by
      simp only [Category.assoc]
      rw [gs, ← Category.assoc, hs]
      simp only [Category.assoc]) (ht.comp gt)
end Chain
namespace PseudoMorphism

def Hom.comp {X Y X' Y' X'' Y'' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    {r : PseudoMorphism W X'' Y''} (h : Hom p q) (g : Hom q r) : Hom p r where
  source := h.source ≫ g.source
  target := h.target ≫ g.target
  intermediate := h.intermediate ≫ g.intermediate
  shape_eq := h.shape_eq.trans g.shape_eq
  first_square := by
    simp only [Category.assoc]
    rw [g.first_square, ← Category.assoc, h.first_square]
    simp only [Category.assoc]
  tail := by
    have hh := h.tail.castShape g.shape_eq
    rw [Chain.castShape_trans] at hh
    exact hh.comp g.tail

@[simp] theorem Hom.comp_source {X Y X' Y' X'' Y'' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    {r : PseudoMorphism W X'' Y''} (h : Hom p q) (g : Hom q r) :
    (h.comp g).source = h.source ≫ g.source := rfl
@[simp] theorem Hom.comp_target {X Y X' Y' X'' Y'' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    {r : PseudoMorphism W X'' Y''} (h : Hom p q) (g : Hom q r) :
    (h.comp g).target = h.target ≫ g.target := rfl
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison