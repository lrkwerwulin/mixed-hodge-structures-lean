import CodexAIGCComparisonChains

/-! Actual realization of a mapped comparison zigzag is realization after
composition of functors, including its backwards arrows. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v' u'' v''
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
  {W : MorphismProperty C} {V : MorphismProperty D}

namespace Chain
theorem toIso_map_hom (F : C ⥤ D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
    (G : D ⥤ E) (hG : V.IsInvertedBy G)
    (hGF : W.IsInvertedBy (F ⋙ G))
    {s : Shape} {X Y : C} (c : Chain W s X Y) :
    ((c.map F V hF).toIso G hG).hom = (c.toIso (F ⋙ G) hGF).hom := by
  induction c with
  | nil X => rfl
  | @forward s X M Y f hf tail ih =>
    letI := hG (F.map f) (hF f hf)
    change G.map (F.map f) ≫ ((tail.map F V hF).toIso G hG).hom =
      G.map (F.map f) ≫ (tail.toIso (F ⋙ G) hGF).hom
    rw [ih]
  | @backward s X M Y f hf tail ih =>
    letI := hG (F.map f) (hF f hf)
    change inv (G.map (F.map f)) ≫ ((tail.map F V hF).toIso G hG).hom =
      inv (G.map (F.map f)) ≫ (tail.toIso (F ⋙ G) hGF).hom
    rw [ih]
end Chain

namespace PseudoMorphism
def map (F : C ⥤ D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
    {X Y : C} (p : PseudoMorphism W X Y) :
    PseudoMorphism V (F.obj X) (F.obj Y) where
  intermediate := F.obj p.intermediate
  first := F.map p.first
  shape := p.shape
  tail := p.tail.map F V hF

theorem realize_map (F : C ⥤ D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
    (G : D ⥤ E) (hG : V.IsInvertedBy G)
    (hGF : W.IsInvertedBy (F ⋙ G))
    {X Y : C} (p : PseudoMorphism W X Y) :
    (p.map F hF).realize G hG = p.realize (F ⋙ G) hGF := by
  unfold realize map
  rw [Chain.toIso_map_hom]
  rfl
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
