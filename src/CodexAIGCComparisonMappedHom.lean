import CodexAIGCComparisonMappedRealization
import CodexAIGCComparisonChainMorphisms

/-! Component diagrams transported by an actual functor.
Prepared source: not yet compiled. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {W : MorphismProperty C} {V : MorphismProperty D}
namespace Chain
variable (F : C ⥤ D)
  (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))

theorem map_castShape {s t : Shape} {X Y : C} (e : s=t) (c : Chain W s X Y) :
    (c.castShape e).map F V hF = (c.map F V hF).castShape e := by
  cases e
  rfl

def Hom.map {s : Shape} {X Y X' Y' : C}
    {c : Chain W s X Y} {d : Chain W s X' Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : Hom W c d a b) : Hom V (c.map F V hF) (d.map F V hF) (F.map a) (F.map b) := by
  induction h with
  | nil a => exact .nil (F.map a)
  | forward square rest ih =>
    exact .forward (by simpa only [CategoryTheory.Functor.map_comp] using congrArg F.map square) ih
  | backward square rest ih =>
    exact .backward (by simpa only [CategoryTheory.Functor.map_comp] using congrArg F.map square) ih
end Chain
namespace PseudoMorphism
variable (F : C ⥤ D)
  (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))

def Hom.map {X Y X' Y' : C} {p : PseudoMorphism W X Y} {q : PseudoMorphism W X' Y'}
    (h : Hom p q) : Hom (p.map F hF) (q.map F hF) where
  source := F.map h.source
  target := F.map h.target
  intermediate := F.map h.intermediate
  shape_eq := h.shape_eq
  first_square := by simpa only [PseudoMorphism.map,CategoryTheory.Functor.map_comp] using congrArg F.map h.first_square
  tail := by
    have hh := h.tail.map F hF
    simpa only [PseudoMorphism.map,Chain.map_castShape] using hh
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison