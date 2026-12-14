import CodexAIGCStacksNormalSchemeDecomposition431
import CodexAIGCStacksNoetherianComponents431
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

/-- A locally Noetherian scheme is normal if and only if it is isomorphic to a coproduct of normal
integral schemes. -/
theorem isNormal_iff_exists_iso_coproduct_integral_normal
    (X : Scheme.{u}) [IsLocallyNoetherian X] :
    IsNormal X ↔
      ∃ (ι : Type u) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) :=
  isNormal_iff_exists_iso_coproduct (X := X) (finite_irreducibleComponents_of_isCompact X)

/-- A Noetherian scheme is normal if and only if it is isomorphic to a finite coproduct of normal
integral schemes. -/
theorem isNormal_iff_exists_iso_finite_coproduct_integral_normal
    (X : Scheme.{u}) [IsNoetherian X] :
    IsNormal X ↔
      ∃ (ι : Type u) (_ : Finite ι) (Y : ι → Scheme.{u})
          (_ : ∀ i, IsNormal (Y i)) (_ : ∀ i, IsIntegral (Y i)),
        Nonempty (X ≅ ∐ Y) := by
  have h := isNormal_iff_exists_iso_coproduct_integral_normal X
  constructor
  · intro hnormal
    obtain ⟨ι, Y, hnormalY, hintegralY, ⟨e⟩⟩ := h.mp hnormal
    let : CompactSpace (Σ i, Y i) := (e.hom.homeomorph.trans (sigmaMk Y).symm).compactSpace
    let : TopologicalSpace ι := ⊥
    let : DiscreteTopology ι := ⟨rfl⟩
    have hsurj : Function.Surjective (Sigma.fst : (Σ i, Y i) → ι) := fun i ↦ by
      let : IsIntegral (Y i) := hintegralY i
      exact ⟨⟨i, Classical.choice (IsIntegral.nonempty : Nonempty (Y i))⟩, rfl⟩
    have hc : IsCompact (Set.univ : Set ι) := by
      simpa [Set.range_eq_univ.mpr hsurj] using isCompact_univ.image
        (continuous_sigma fun _ ↦ continuous_const : Continuous (Sigma.fst : (Σ i, Y i) → ι))
    let : Finite ι := Finite.of_finite_univ hc.finite_of_discrete
    exact ⟨ι, inferInstance, Y, hnormalY, hintegralY, ⟨e⟩⟩
  · rintro ⟨ι, _, Y, hnormalY, hintegralY, e⟩; exact h.mpr ⟨ι, Y, hnormalY, hintegralY, e⟩

end AlgebraicGeometry

#print axioms AlgebraicGeometry.isNormal_iff_exists_iso_coproduct_integral_normal
#print axioms AlgebraicGeometry.isNormal_iff_exists_iso_finite_coproduct_integral_normal
