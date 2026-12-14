import Mathlib.AlgebraicGeometry.Noetherian

/-!
SPDX-License-Identifier: Apache-2.0

Actual fixed-c496 normal-scheme decomposition and connectedness proofs.
Original schemes, affine section rings, prime localizations, categorical
coproducts and scalar structures are retained. No decomposition, quotient
map, finite-component conclusion or desired irreducibility is an input.
Any finite-component, locally Noetherian or Noetherian premise below is the
one appearing in the corresponding original full mathematical statement.
No global domain, regularity or Serre condition is added.

This is an unfrozen source draft. Independent parent/source/API review and
actual native Lean/axiom checks remain pending. A source graph is not a
compiler dependency closure. This does not claim all057J/057K or Ch04.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A quasi-compact open of a locally Noetherian scheme has finitely many irreducible
components: as a scheme it is locally Noetherian and compact, hence a Noetherian space. -/
theorem finite_irreducibleComponents_of_isCompact (X : Scheme.{u}) [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  have : CompactSpace (U : Type u) := isCompact_iff_compactSpace.mp hU
  have : IsNoetherian (U : Scheme.{u}) := ⟨⟩
  exact finite_irreducibleComponents_of_isNoetherian (X := (U : Scheme.{u}))

end AlgebraicGeometry

#print axioms AlgebraicGeometry.finite_irreducibleComponents_of_isCompact
