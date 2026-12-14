import CodexAIGCComparisonFunctorTransport
import CodexAIGCComparisonCohomology
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! The cohomology of a genuinely realized comparison pseudo-morphism agrees
with realization of its actual cohomology maps, including backward arrows. -/
noncomputable section
universe u v w
namespace CodexAIGC.MixedHodge.Comparison.BoundedCochain
open CategoryTheory
variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

def derivedCohomologyIso (n : ℤ) :
    derivedFunctor C ⋙ DerivedCategory.homologyFunctor C n ≅ cohomologyFunctor C n :=
  Functor.isoWhiskerLeft (forget C) (DerivedCategory.homologyFunctorFactors C n)

theorem quasiIso_inverted_derived_cohomology (n : ℤ) :
    (quasiIso C).IsInvertedBy (derivedFunctor C ⋙ DerivedCategory.homologyFunctor C n) := by
  intro X Y f hf
  letI : IsIso ((derivedFunctor C).map f) := quasiIso_inverted C f hf
  exact inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor C n).map
    ((derivedFunctor C).map f)))

theorem derivedMorphism_cohomology {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) (n : ℤ) :
    (derivedCohomologyIso C n).hom.app X ≫ comparisonCohomologyMap C p n =
      (DerivedCategory.homologyFunctor C n).map (derivedMorphism C p) ≫
        (derivedCohomologyIso C n).hom.app Y := by
  have h := p.realize_naturality (derivedCohomologyIso C n).hom
    (quasiIso_inverted_derived_cohomology C n) (quasiIso_inverted_cohomology C n)
  rw [← p.realize_postcomp (derivedFunctor C) (quasiIso_inverted C)
    (DerivedCategory.homologyFunctor C n) (quasiIso_inverted_derived_cohomology C n)] at h
  exact h

end CodexAIGC.MixedHodge.Comparison.BoundedCochain
