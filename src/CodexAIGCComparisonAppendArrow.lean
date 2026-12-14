import CodexAIGCComparisonChains

/-! Appending a genuine final comparison arrow to a zigzag.
Prepared source: not yet compiled. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

def Shape.snocForward : Shape → Shape
  | .nil => .forward .nil
  | .forward s => .forward s.snocForward
  | .backward s => .backward s.snocForward

namespace Chain
def snocForward {Y Z : C} (g : Y ⟶ Z) (hg : W g) :
    {s : Shape} → {X : C} → Chain W s X Y → Chain W s.snocForward X Z
  | _, _, .nil Y => .forward g hg (.nil Z)
  | _, _, .forward f hf t => .forward f hf (t.snocForward g hg)
  | _, _, .backward f hf t => .backward f hf (t.snocForward g hg)
end Chain
namespace PseudoMorphism

def postcompose {X Y Z : C} (p : PseudoMorphism W X Y) (g : Y ⟶ Z) (hg : W g) :
    PseudoMorphism W X Z where
  intermediate := p.intermediate
  first := p.first
  shape := p.shape.snocForward
  tail := p.tail.snocForward g hg
end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison