import CodexAIGCStacksRelativeDimensionDefs431
import CodexAIGCStacksRelativeDimensionLocalization431
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
SPDX-License-Identifier: Apache-2.0

The actual prime of kappa(p) tensor S corresponding to the original q, with
p the contraction of q.  The canonical point is supplied by native431's real
preimageHomeomorphFiber; no fiber point or comparison dimension is an input.
The already-proved point-local Step A then constructs an actual localization
whose whole fiber has exactly the original relative dimension.

No finite-type, Noetherian, flatness or desired normalization hypothesis is
added.  This does not prove the subsequent normalization or all of00QE/0520.
New native compilation and axiom checks remain pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TopologicalSpace

namespace CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431

/-- The canonical actual fiber prime over the very same original q. -/
def canonicalFiberPoint (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] :
    PrimeSpectrum ((q.comap (algebraMap R S)).Fiber S) :=
  (PrimeSpectrum.preimageHomeomorphFiber R S
    (PrimeSpectrum.comap (algebraMap R S) ⟨q, ‹_›⟩)) ⟨⟨q, ‹_›⟩, rfl⟩

/-- Its contraction along the literal fiber map is the original prime q. -/
theorem canonicalFiberPoint_comap (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] :
    PrimeSpectrum.comap
      (RelativeDimensionLocalization431.fiberMap R S (q.comap (algebraMap R S)))
      (canonicalFiberPoint R S q) = ⟨q, ‹_›⟩ := by
  exact congrArg Subtype.val
    ((PrimeSpectrum.preimageHomeomorphFiber R S
      (PrimeSpectrum.comap (algebraMap R S) ⟨q, ‹_›⟩)).symm_apply_apply
        ⟨⟨q, ‹_›⟩, rfl⟩)

/-- The original topological-fiber relative dimension is exactly the local
0055 dimension at its canonical actual residue-field tensor-fiber point. -/
theorem relativeDimensionAt_eq_canonicalFiberPoint
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] :
    RelativeDimension431.relativeDimensionAt R q =
      AffineModules.topologicalKrullDimAt
        (PrimeSpectrum ((q.comap (algebraMap R S)).Fiber S))
        (canonicalFiberPoint R S q) := by
  exact (AffineModules.topologicalKrullDimAt_eq_of_isOpenEmbedding
    (PrimeSpectrum.preimageHomeomorphFiber R S
      (PrimeSpectrum.comap (algebraMap R S) ⟨q, ‹_›⟩)).isOpenEmbedding
    ⟨⟨q, ‹_›⟩, rfl⟩).symm

/-- From the original relative dimension alone, construct g outside q whose
actual localized residue-field fiber has whole dimension exactly n. -/
theorem exists_localization_fiber_dimension_eq_of_relativeDimensionAt
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] (n : ℕ)
    (hdim : RelativeDimension431.relativeDimensionAt R q = (n : ℕ∞)) :
    ∃ g : S, g ∉ q ∧
      topologicalKrullDim
        (PrimeSpectrum ((q.comap (algebraMap R S)).Fiber (Localization.Away g))) =
          (n : ℕ∞) := by
  exact RelativeDimensionLocalization431.exists_localization_fiber_dimension_eq
    R S ⟨q, ‹_›⟩ (q.comap (algebraMap R S)) (canonicalFiberPoint R S q)
    (canonicalFiberPoint_comap R S q) n
    ((relativeDimensionAt_eq_canonicalFiberPoint R S q).symm.trans hdim)

end CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431

#print axioms CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431.canonicalFiberPoint
#print axioms CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431.canonicalFiberPoint_comap
#print axioms CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431.relativeDimensionAt_eq_canonicalFiberPoint
#print axioms CodexAIGC.Stacks.RelativeDimensionCanonicalFiber431.exists_localization_fiber_dimension_eq_of_relativeDimensionAt
