import CodexAIGCStacksRelativeDimensionCanonicalFiber431
import CodexAIGCStacksRelativeDimensionNormalization431
import CodexAIGCStacksRelativeDimensionGeneratorLift431
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
The genuine local normalization and generator-lift portion of00QE, starting
from the original q and its exact original relative dimension.  The principal
localization is constructed; its actual residue-field fibre is normalized with
literal Fin n variables; the generators are then lifted to that same original
localized algebra, with finite and injective evaluation proved on their actual
fibre images.

This source-only draft awaits independent reviews of the exact canonical-fibre
and generator-lift parents before freezing.  Residue-field descent and the
quasi-finite-locus assembly of all00QE/0520/057K/057L remain open.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace

namespace CodexAIGC.Stacks.RelativeDimensionFiniteLift431

/-- A finite-type algebra with original relative dimension n at q admits an
actual principal localization away from q whose actual fibre is finite over
the evaluation at exactly n elements of that very localized algebra.
Injectivity is also retained.  No fibre normalization, denominator lift or
finite lifted map is added as an input. -/
theorem exists_principal_localization_finite_fiber_generators
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] (q : Ideal S) [q.IsPrime] (n : ℕ)
    (hdim : RelativeDimension431.relativeDimensionAt R q = (n : ℕ∞)) :
    ∃ g : S, g ∉ q ∧
      topologicalKrullDim
        (PrimeSpectrum ((q.comap (algebraMap R S)).Fiber (Localization.Away g))) =
          (n : ℕ∞) ∧
      ∃ y : Fin n → Localization.Away g,
        Function.Injective (MvPolynomial.aeval
          (fun i => RelativeDimensionLocalization431.fiberMap R (Localization.Away g)
            (q.comap (algebraMap R S)) (y i)) :
          MvPolynomial (Fin n) (q.comap (algebraMap R S)).ResidueField →ₐ[
            (q.comap (algebraMap R S)).ResidueField]
            (q.comap (algebraMap R S)).Fiber (Localization.Away g)) ∧
        (MvPolynomial.aeval
          (fun i => RelativeDimensionLocalization431.fiberMap R (Localization.Away g)
            (q.comap (algebraMap R S)) (y i)) :
          MvPolynomial (Fin n) (q.comap (algebraMap R S)).ResidueField →ₐ[
            (q.comap (algebraMap R S)).ResidueField]
            (q.comap (algebraMap R S)).Fiber (Localization.Away g)).Finite := by
  obtain ⟨g, hg, hdimG⟩ :=
    RelativeDimensionCanonicalFiber431.exists_localization_fiber_dimension_eq_of_relativeDimensionAt
      R S q n hdim
  letI : Algebra.FiniteType R (Localization.Away g) := inferInstance
  obtain ⟨z, hzinj, hzfin⟩ :=
    RelativeDimensionNormalization431.exists_finite_injective_aeval_fiber_of_dimension
      R (Localization.Away g) (q.comap (algebraMap R S)) n hdimG
  obtain ⟨y, c, hc, hy, hyinj, hyfin⟩ :=
    RelativeDimensionGeneratorLift431.exists_finite_injective_fiber_generator_lift
      R (Localization.Away g) (q.comap (algebraMap R S)) z hzinj hzfin
  exact ⟨g, hg, hdimG, y, hyinj, hyfin⟩

end CodexAIGC.Stacks.RelativeDimensionFiniteLift431

#print axioms CodexAIGC.Stacks.RelativeDimensionFiniteLift431.exists_principal_localization_finite_fiber_generators

