import CodexAIGCStacksTopologicalKrullDimensionAt0055
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from exact AxiomMath/Stacks c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/RingTheory/RelativeDimension/Defs.lean, definition at line 123.
The point-dimension function is the existing native431 port of Stacks0055.
-/

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.Stacks.RelativeDimension431

/-- The relative dimension at the original prime, defined on the literal
preimage of its contraction in the original prime spectrum. -/
def relativeDimensionAt (R : Type*) {S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) [q.IsPrime] : WithBot ℕ∞ :=
  AffineModules.topologicalKrullDimAt
    ↥(PrimeSpectrum.comap (algebraMap R S) ⁻¹'
        {PrimeSpectrum.comap (algebraMap R S) ⟨q, ‹_›⟩}) ⟨⟨q, ‹_›⟩, rfl⟩

end CodexAIGC.Stacks.RelativeDimension431

#print axioms CodexAIGC.Stacks.RelativeDimension431.relativeDimensionAt
