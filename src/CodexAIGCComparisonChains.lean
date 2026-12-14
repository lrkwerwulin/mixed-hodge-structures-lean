import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy

/-! Finite comparison chains: one arbitrary forward arrow followed by
a finite zigzag of arrows in a specified morphism property. -/
noncomputable section
universe u v u' v'
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory

inductive Shape where
  | nil
  | forward (tail : Shape)
  | backward (tail : Shape)

def Shape.length : Shape → ℕ
  | .nil => 0
  | .forward s => s.length+1
  | .backward s => s.length+1

variable {C : Type u} [Category.{v} C]

inductive Chain (W : MorphismProperty C) : Shape → C → C → Type (max u v) where
  | nil (X : C) : Chain W .nil X X
  | forward {s : Shape} {X Y Z : C} (f : X ⟶ Y) (hf : W f)
      (tail : Chain W s Y Z) : Chain W (.forward s) X Z
  | backward {s : Shape} {X Y Z : C} (f : Y ⟶ X) (hf : W f)
      (tail : Chain W s Y Z) : Chain W (.backward s) X Z

namespace Chain
variable {W : MorphismProperty C} {D : Type u'} [Category.{v'} D]

def castShape {s s' : Shape} {X Y : C} (h : s=s') (c : Chain W s X Y) : Chain W s' X Y := by
  cases h
  exact c

/-- Every arrow of the tail becomes an actual isomorphism. -/
def toIso (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    {s : Shape} → {X Y : C} → Chain W s X Y → (F.obj X ≅ F.obj Y)
  | _, _, _, .nil X => Iso.refl (F.obj X)
  | _, _, _, .forward f hf tail => by
      letI : IsIso (F.map f) := hF f hf
      exact asIso (F.map f) ≪≫ toIso F hF tail
  | _, _, _, .backward f hf tail => by
      letI : IsIso (F.map f) := hF f hf
      exact (asIso (F.map f)).symm ≪≫ toIso F hF tail

def map (F : C ⥤ D) (W' : MorphismProperty D)
    (hF : ∀ {X Y : C} (f : X ⟶ Y), W f → W' (F.map f)) :
    {s : Shape} → {X Y : C} → Chain W s X Y → Chain W' s (F.obj X) (F.obj Y)
  | _, _, _, .nil X => .nil (F.obj X)
  | _, _, _, .forward f hf tail => .forward (F.map f) (hF f hf) (map F W' hF tail)
  | _, _, _, .backward f hf tail => .backward (F.map f) (hF f hf) (map F W' hF tail)

end Chain

structure PseudoMorphism (W : MorphismProperty C) (X Y : C) where
  intermediate : C
  first : X ⟶ intermediate
  shape : Shape
  tail : Chain W shape intermediate Y

namespace PseudoMorphism
variable {W : MorphismProperty C} {X Y : C} {D : Type u'} [Category.{v'} D]

def IsPseudoIso (p : PseudoMorphism W X Y) : Prop := W p.first

def realize (p : PseudoMorphism W X Y) (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    F.obj X ⟶ F.obj Y := F.map p.first ≫ (p.tail.toIso F hF).hom

theorem isIso_realize (p : PseudoMorphism W X Y) (hp : p.IsPseudoIso)
    (F : C ⥤ D) (hF : W.IsInvertedBy F) : IsIso (p.realize F hF) := by
  letI : IsIso (F.map p.first) := hF p.first hp
  unfold realize
  infer_instance

def direct (f : X ⟶ Y) : PseudoMorphism W X Y where
  intermediate := Y
  first := f
  shape := .nil
  tail := .nil Y

@[simp] theorem realize_direct (f : X ⟶ Y) (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    (direct (W:=W) f).realize F hF=F.map f := by
  simp [direct,realize,Chain.toIso]

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
