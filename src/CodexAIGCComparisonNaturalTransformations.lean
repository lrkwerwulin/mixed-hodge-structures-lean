import CodexAIGCComparisonMappedHom

/-! Prepared, unverified: an actual natural transformation gives a raw
component diagram between fully mapped kappa chains. All intermediate
vertices and backwards squares remain explicit data. -/
noncomputable section
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {W : MorphismProperty C} {V : MorphismProperty D}
  (F G : C ⥤ D)
  (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
  (hG : ∀ {X Y : C} (f : X ⟶ Y), W f → V (G.map f)) (τ : F ⟶ G)
namespace Chain

def mapNaturalHom {s : Shape} {X Y : C} (c : Chain W s X Y) :
    Hom V (c.map F V hF) (c.map G V hG) (τ.app X) (τ.app Y) := by
  induction c with
  | nil X => exact .nil (τ.app X)
  | forward f hf tail ih => exact .forward (τ.naturality f).symm ih
  | backward f hf tail ih => exact .backward (τ.naturality f).symm ih
end Chain
namespace PseudoMorphism

def mapNaturalHom {X Y : C} (p : PseudoMorphism W X Y) :
    Hom (p.map F hF) (p.map G hG) where
  source := τ.app X
  target := τ.app Y
  intermediate := τ.app p.intermediate
  shape_eq := rfl
  first_square := (τ.naturality p.first).symm
  tail := p.tail.mapNaturalHom F G hF hG τ

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison