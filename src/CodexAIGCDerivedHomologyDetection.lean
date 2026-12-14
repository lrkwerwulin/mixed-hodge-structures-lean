import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Actual derived-category morphisms between localized complexes are
isomorphisms exactly when all actual cohomology maps are isomorphisms.
The proof uses genuine roofs, rather than adding conservativity as an axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace CodexAIGC.MixedHodge.Comparison
open CategoryTheory
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem derived_isIso_of_homology_isIso {X Y : CochainComplex C ℤ}
    (f : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y)
    (hf : ∀ n : ℤ, IsIso ((DerivedCategory.homologyFunctor C n).map f)) : IsIso f := by
  obtain ⟨Z,s,hs,g,he⟩ := DerivedCategory.right_fac f
  letI := hs
  have hg : ∀ n : ℤ, IsIso ((DerivedCategory.homologyFunctor C n).map
      (DerivedCategory.Q.map g)) := by
    intro n
    have hcomp : IsIso ((DerivedCategory.homologyFunctor C n).map
        (inv (DerivedCategory.Q.map s)) ≫
          (DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g)) := by
      rw [← CategoryTheory.Functor.map_comp, ← he]
      exact hf n
    letI := hcomp
    exact IsIso.of_isIso_comp_left
      ((DerivedCategory.homologyFunctor C n).map (inv (DerivedCategory.Q.map s)))
      ((DerivedCategory.homologyFunctor C n).map (DerivedCategory.Q.map g))
  have hq : QuasiIso g := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors C n) g).mp (hg n)
  letI : IsIso (DerivedCategory.Q.map g) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso C g).mpr hq
  rw [he]
  infer_instance

theorem derived_isIso_iff_homology_isIso {X Y : CochainComplex C ℤ}
    (f : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    IsIso f ↔ ∀ n : ℤ, IsIso ((DerivedCategory.homologyFunctor C n).map f) := by
  constructor
  · intro hf n
    letI := hf
    infer_instance
  · exact derived_isIso_of_homology_isIso f

end CodexAIGC.MixedHodge.Comparison
