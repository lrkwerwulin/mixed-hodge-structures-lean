import CodexAIGCComparisonChains

/-! Componentwise commuting diagrams between finite comparison chains
of the same shape, and morphisms of pseudo-morphisms. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C]

namespace Chain
inductive Hom (W : MorphismProperty C) :
    {s : Shape} → {X Y X' Y' : C} →
      Chain W s X Y → Chain W s X' Y' → (X ⟶ X') → (Y ⟶ Y') → Type (max u v) where
  | nil {X X' : C} (u : X ⟶ X') : Hom W (.nil X) (.nil X') u u
  | forward {s : Shape} {X M Y X' M' Y' : C}
      {f : X ⟶ M} {f' : X' ⟶ M'} {hf : W f} {hf' : W f'}
      {tail : Chain W s M Y} {tail' : Chain W s M' Y'}
      {u : X ⟶ X'} {v : Y ⟶ Y'} {w : M ⟶ M'}
      (square : u ≫ f'=f ≫ w) (rest : Hom W tail tail' w v) :
      Hom W (.forward f hf tail) (.forward f' hf' tail') u v
  | backward {s : Shape} {X M Y X' M' Y' : C}
      {f : M ⟶ X} {f' : M' ⟶ X'} {hf : W f} {hf' : W f'}
      {tail : Chain W s M Y} {tail' : Chain W s M' Y'}
      {u : X ⟶ X'} {v : Y ⟶ Y'} {w : M ⟶ M'}
      (square : w ≫ f'=f ≫ u) (rest : Hom W tail tail' w v) :
      Hom W (.backward f hf tail) (.backward f' hf' tail') u v

def Hom.id {W : MorphismProperty C} :
    {s : Shape} → {X Y : C} → (c : Chain W s X Y) → Hom W c c (𝟙 X) (𝟙 Y)
  | _, _, _, .nil X => .nil (𝟙 X)
  | _, _, _, .forward _ _ tail => .forward (by simp) (Hom.id tail)
  | _, _, _, .backward _ _ tail => .backward (by simp) (Hom.id tail)
end Chain

namespace PseudoMorphism
variable {W : MorphismProperty C} {X Y X' Y' : C}

structure Hom (p : PseudoMorphism W X Y) (q : PseudoMorphism W X' Y') where
  source : X ⟶ X'
  target : Y ⟶ Y'
  intermediate : p.intermediate ⟶ q.intermediate
  shape_eq : p.shape=q.shape
  first_square : source ≫ q.first=p.first ≫ intermediate
  tail : Chain.Hom W (p.tail.castShape shape_eq) q.tail intermediate target

def Hom.id (p : PseudoMorphism W X Y) : Hom p p where
  source := 𝟙 X
  target := 𝟙 Y
  intermediate := 𝟙 p.intermediate
  shape_eq := rfl
  first_square := by simp
  tail := Chain.Hom.id p.tail

end PseudoMorphism
end CodexAIGC.MixedHodge.Comparison
