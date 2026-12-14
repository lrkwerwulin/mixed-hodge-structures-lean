import CodexAIGCComparisonMappedHom
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
namespace CodexAIGC.ComparisonConstantHom
open CategoryTheory CategoryTheory.Limits
open MixedHodge.Comparison
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {W : MorphismProperty C} (Z : C) (hZ : W (𝟙 Z))

def preserves {X Y : C} (f : X ⟶ Y) (_hf : W f) :
    W ((Functor.const C).obj Z |>.map f) := hZ

def tailHom {s : Shape} {X Y : C} (c : Chain W s X Y) :
    Chain.Hom W c (c.map ((Functor.const C).obj Z) W (preserves Z hZ)) 0 0 := by
  induction c with
  | nil X => exact .nil 0
  | forward f hf tail ih => exact .forward (by simp) ih
  | backward f hf tail ih => exact .backward (by simp) ih

def hom {X Y : C} (p : PseudoMorphism W X Y) :
    PseudoMorphism.Hom p (p.map ((Functor.const C).obj Z) (preserves Z hZ)) where
  source := 0
  target := 0
  intermediate := 0
  shape_eq := rfl
  first_square := by simp [PseudoMorphism.map]
  tail := tailHom Z hZ p.tail

@[simp] theorem source {X Y : C} (p : PseudoMorphism W X Y) :
    (hom Z hZ p).source = 0 := rfl
@[simp] theorem target {X Y : C} (p : PseudoMorphism W X Y) :
    (hom Z hZ p).target = 0 := rfl

end CodexAIGC.ComparisonConstantHom
