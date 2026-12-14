import CodexAIGCComparisonMappedAppend
import CodexAIGCComparisonNaturalTransformations

/-! Prepared, unverified: actual component diagrams extend across an
appended endpoint arrow. No kappa data is forgotten or replaced by a Prop. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}
namespace Chain

theorem castShape_snocForward {s t : Shape} {X Y Z : C} (e : s=t)
    (c : Chain W s X Y) (g : Y ⟶ Z) (hg : W g) :
    (c.snocForward g hg).castShape (congrArg Shape.snocForward e) =
      (c.castShape e).snocForward g hg := by
  cases e
  rfl

def Hom.snocForward {s : Shape} {X Y X' Y' Z Z' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} (h : Hom W c d a b)
    (g : Y ⟶ Z) (hg : W g) (g' : Y' ⟶ Z') (hg' : W g')
    (z : Z ⟶ Z') (square : b ≫ g'=g ≫ z) :
    Hom W (c.snocForward g hg) (d.snocForward g' hg') a z := by
  induction h with
  | nil b => exact .forward square (.nil z)
  | forward sq rest ih => exact .forward sq (ih g hg g' hg' square)
  | backward sq rest ih => exact .backward sq (ih g hg g' hg' square)
end Chain
namespace PseudoMorphism

def Hom.postcompose {X Y X' Y' Z Z' : C}
    {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    (h : Hom p q) (g : Y ⟶ Z) (hg : W g) (g' : Y' ⟶ Z') (hg' : W g')
    (z : Z ⟶ Z') (square : h.target ≫ g'=g ≫ z) :
    Hom (p.postcompose g hg) (q.postcompose g' hg') where
  source := h.source
  target := z
  intermediate := h.intermediate
  shape_eq := congrArg Shape.snocForward h.shape_eq
  first_square := h.first_square
  tail := by
    change Chain.Hom W
      ((p.tail.snocForward g hg).castShape (congrArg Shape.snocForward h.shape_eq))
      (q.tail.snocForward g' hg') h.intermediate z
    rw [Chain.castShape_snocForward]
    exact h.tail.snocForward g hg g' hg' z square

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison