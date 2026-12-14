import CodexAIGCBoundedCochainComparisons
import CodexAIGCComparisonNaturality

/-! The actual derived morphisms of bounded-below cochain comparison
chains respect the componentwise commuting diagrams of Definition 2.31. -/
noncomputable section
universe u v w
namespace CodexAIGC.MixedHodge.Comparison.BoundedCochain
open CategoryTheory
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {X Y X' Y' : BoundedCochain C}
  {p : PseudoMorphism C X Y} {q : PseudoMorphism C X' Y'}

theorem derivedMorphism_square (h : Comparison.PseudoMorphism.Hom p q) :
    DerivedCategory.Q.map (h.source : X.complex ⟶ X'.complex) ≫ derivedMorphism C q =
      derivedMorphism C p ≫ DerivedCategory.Q.map (h.target : Y.complex ⟶ Y'.complex) :=
  h.realize_square (derivedFunctor C) (quasiIso_inverted C)

end CodexAIGC.MixedHodge.Comparison.BoundedCochain
