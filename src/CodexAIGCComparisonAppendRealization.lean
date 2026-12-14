import CodexAIGCComparisonAppendArrow

/-! Prepared, unverified realization of the actual appended comparison arrow. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
universe u v w z
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{z} D]
  {W : MorphismProperty C}
namespace Chain

theorem snocForward_toIso_hom (F : C ⥤ D) (hF : W.IsInvertedBy F)
    {X Y Z : C} {s : Shape} (t : Chain W s X Y) (g : Y ⟶ Z) (hg : W g) :
    ((t.snocForward g hg).toIso F hF).hom = (t.toIso F hF).hom ≫ F.map g := by
  induction t with
  | nil Y => simp [snocForward,toIso]
  | @forward s X M Y f hf tail ih =>
    letI := hF f hf
    change F.map f ≫ ((tail.snocForward g hg).toIso F hF).hom =
      (F.map f ≫ (tail.toIso F hF).hom) ≫ F.map g
    rw [ih,Category.assoc]
  | @backward s X M Y f hf tail ih =>
    letI := hF f hf
    change inv (F.map f) ≫ ((tail.snocForward g hg).toIso F hF).hom =
      (inv (F.map f) ≫ (tail.toIso F hF).hom) ≫ F.map g
    rw [ih,Category.assoc]
end Chain
namespace PseudoMorphism

theorem realize_postcompose_arrow (F : C ⥤ D) (hF : W.IsInvertedBy F)
    {X Y Z : C} (p : PseudoMorphism W X Y) (g : Y ⟶ Z) (hg : W g) :
    (p.postcompose g hg).realize F hF = p.realize F hF ≫ F.map g := by
  unfold realize postcompose
  rw [Chain.snocForward_toIso_hom,Category.assoc]
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
