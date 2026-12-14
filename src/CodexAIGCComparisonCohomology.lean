import CodexAIGCBoundedCoefficientComparisons
import CodexAIGCComparisonNaturality

/-! The cohomology maps and isomorphisms of actual finite comparison chains.
No derived-category choice is required for this realization. -/
noncomputable section
universe u v
namespace CodexAIGC.MixedHodge.Comparison.BoundedCochain
open CategoryTheory
variable (C : Type u) [Category.{v} C] [Abelian C]

def cohomologyFunctor (n : ℤ) : BoundedCochain C ⥤ C :=
  forget C ⋙ HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n

theorem quasiIso_inverted_cohomology (n : ℤ) :
    (quasiIso C).IsInvertedBy (cohomologyFunctor C n) := by
  intro X Y f hf
  letI : QuasiIso (f : X.complex ⟶ Y.complex) := hf
  exact (quasiIsoAt_iff_isIso_homologyMap
    (f : X.complex ⟶ Y.complex) n).mp inferInstance

def comparisonCohomologyMap {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) (n : ℤ) : X.complex.homology n ⟶ Y.complex.homology n :=
  p.realize (cohomologyFunctor C n) (quasiIso_inverted_cohomology C n)

def comparisonCohomologyIso {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) (hp : p.IsPseudoIso) (n : ℤ) :
    X.complex.homology n ≅ Y.complex.homology n := by
  letI : IsIso (comparisonCohomologyMap C p n) :=
    p.isIso_realize hp (cohomologyFunctor C n) (quasiIso_inverted_cohomology C n)
  exact asIso (comparisonCohomologyMap C p n)

@[simp] theorem comparisonCohomologyIso_hom {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) (hp : p.IsPseudoIso) (n : ℤ) :
    (comparisonCohomologyIso C p hp n).hom = comparisonCohomologyMap C p n := rfl

variable {C}

theorem comparisonCohomologyMap_square {X Y X' Y' : BoundedCochain C}
    {p : PseudoMorphism C X Y} {q : PseudoMorphism C X' Y'}
    (h : Comparison.PseudoMorphism.Hom p q) (n : ℤ) :
    HomologicalComplex.homologyMap (h.source : X.complex ⟶ X'.complex) n ≫
      comparisonCohomologyMap C q n = comparisonCohomologyMap C p n ≫
      HomologicalComplex.homologyMap (h.target : Y.complex ⟶ Y'.complex) n :=
  h.realize_square (cohomologyFunctor C n) (quasiIso_inverted_cohomology C n)

end CodexAIGC.MixedHodge.Comparison.BoundedCochain
