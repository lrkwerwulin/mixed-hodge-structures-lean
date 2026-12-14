import CodexAIGCComparisonMappedRealization

/-! Prepared: composition of actual functors preserves all comparison data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v u' v' u'' v''
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]
  {W : MorphismProperty C} {V : MorphismProperty D} {U : MorphismProperty E}
  (F : C ⥤ D) (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → V (F.map f))
  (G : D ⥤ E) (hG : ∀ {X Y : D} (f : X ⟶ Y), V f → U (G.map f))
  (hGF : ∀ {X Y : C} (f : X ⟶ Y), W f → U ((F ⋙ G).map f))

namespace Chain
theorem map_composition {s : Shape} {X Y : C} (c : Chain W s X Y) :
    (c.map F V hF).map G U hG = c.map (F ⋙ G) U hGF := by
  induction c with
  | nil X => rfl
  | @forward s X M Y f hf tail ih =>
    change Chain.forward (G.map (F.map f)) _ ((tail.map F V hF).map G U hG) =
      Chain.forward (G.map (F.map f)) _ (tail.map (F ⋙ G) U hGF)
    rw [ih]
  | @backward s X M Y f hf tail ih =>
    change Chain.backward (G.map (F.map f)) _ ((tail.map F V hF).map G U hG) =
      Chain.backward (G.map (F.map f)) _ (tail.map (F ⋙ G) U hGF)
    rw [ih]
end Chain

namespace PseudoMorphism
theorem map_composition {X Y : C} (p : PseudoMorphism W X Y) :
    (p.map F hF).map G hG = p.map (F ⋙ G) hGF := by
  cases p with
  | mk M f s tail =>
    change PseudoMorphism.mk (G.obj (F.obj M)) (G.map (F.map f)) s
      ((tail.map F V hF).map G U hG) =
      PseudoMorphism.mk (G.obj (F.obj M)) (G.map (F.map f)) s (tail.map (F ⋙ G) U hGF)
    rw [Chain.map_composition F hF G hG hGF]
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison