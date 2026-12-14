import CodexAIGCBoundedCochainComparisons
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

/-! Genuine bounded-below comparison representatives of actual derived
morphisms and isomorphisms. The intermediate complex is derived from a
bounded-below roof; its existence is not inserted as a new assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
namespace CodexAIGC.MixedHodge.Comparison.BoundedCochain
open CategoryTheory
variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

theorem derivedMorphism_isIso_iff {X Y : BoundedCochain C}
    (p : PseudoMorphism C X Y) :
    IsIso (derivedMorphism C p) ↔ p.IsPseudoIso := by
  constructor
  · intro hp
    letI := hp
    have hcomp : IsIso ((derivedFunctor C).map p.first ≫
        (p.tail.toIso (derivedFunctor C) (quasiIso_inverted C)).hom) := hp
    letI := hcomp
    have hfirst : IsIso ((derivedFunctor C).map p.first) :=
      IsIso.of_isIso_comp_right _
        (p.tail.toIso (derivedFunctor C) (quasiIso_inverted C)).hom
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso C p.first).mp hfirst
  · intro hp
    exact p.isIso_realize hp (derivedFunctor C) (quasiIso_inverted C)

theorem exists_pseudoMorphism_of_derived {X Y : BoundedCochain C}
    (f : DerivedCategory.Q.obj X.complex ⟶ DerivedCategory.Q.obj Y.complex) :
    ∃ p : PseudoMorphism C X Y, derivedMorphism C p = f := by
  obtain ⟨N, hN⟩ := Y.boundedBelow
  letI := hN
  obtain ⟨Z, hZ, g, s, hs, he⟩ := DerivedCategory.left_fac_of_isStrictlyGE f N
  have hq : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso C s).mp hs
  let T : BoundedCochain C := { complex := Z, boundedBelow := ⟨N, hZ⟩ }
  let p : PseudoMorphism C X Y := {
    intermediate := T
    first := g
    shape := .backward .nil
    tail := .backward s hq (.nil Y) }
  refine ⟨p, ?_⟩
  simpa [p, derivedMorphism, derivedFunctor, forget,
    Comparison.PseudoMorphism.realize, Chain.toIso] using he.symm

theorem exists_pseudoIso_of_derived_isIso {X Y : BoundedCochain C}
    (f : DerivedCategory.Q.obj X.complex ⟶ DerivedCategory.Q.obj Y.complex)
    (hf : IsIso f) :
    ∃ p : PseudoMorphism C X Y, p.IsPseudoIso ∧ derivedMorphism C p = f := by
  obtain ⟨p, hp⟩ := exists_pseudoMorphism_of_derived C f
  refine ⟨p, ?_, hp⟩
  apply (derivedMorphism_isIso_iff C p).mp
  rw [hp]
  exact hf

end CodexAIGC.MixedHodge.Comparison.BoundedCochain
