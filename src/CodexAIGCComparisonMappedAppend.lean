import CodexAIGCComparisonMappedRealization
import CodexAIGCComparisonAppendRealization

/-! Prepared, unverified: functors preserve the actual appended comparison
arrow and the complete finite tail, including backwards edges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {W : MorphismProperty C} {V : MorphismProperty D}
  (F : C ⥤ D)
  (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
namespace Chain

theorem map_snocForward {s : Shape} {X Y Z : C}
    (c : Chain W s X Y) (g : Y ⟶ Z) (hg : W g) :
    (c.snocForward g hg).map F V hF =
      (c.map F V hF).snocForward (F.map g) (hF g hg) := by
  induction c with
  | nil X => rfl
  | forward f hf tail ih =>
    simpa only [snocForward,map,Shape.snocForward] using (congrArg (fun t => Chain.forward (F.map f) (hF f hf) t) (ih g hg))
  | backward f hf tail ih =>
    simpa only [snocForward,map,Shape.snocForward] using (congrArg (fun t => Chain.backward (F.map f) (hF f hf) t) (ih g hg))
end Chain
namespace PseudoMorphism

theorem map_postcompose {X Y Z : C} (p : PseudoMorphism W X Y)
    (g : Y ⟶ Z) (hg : W g) :
    (p.postcompose g hg).map F hF =
      (p.map F hF).postcompose (F.map g) (hF g hg) := by
  unfold postcompose map
  congr 1
  exact Chain.map_snocForward F hF p.tail g hg

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison