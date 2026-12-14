import CodexAIGCStacksRelativeDimensionNormalization431
import CodexAIGCStacksRelativeDimensionCanonicalFiber431
import CodexAIGCStacksFibreDimensionAffine431
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Sets.Closeds
import Mathlib.Data.ENat.Basic

/-!
SPDX-License-Identifier: Apache-2.0

Source-only construction of the natural-number value of the actual local
fibre dimension of a locally finite type morphism at its original point.
There is no Noetherian, Henselian, domain, chosen normalization dimension,
chosen fibre point, finite-dimensionality or dimension-equality hypothesis.

An actual spectrum point makes the original finite-type field algebra
nontrivial. Native Noether normalization and the existing finite-injective
dimension theorem give a natural whole-spectrum dimension. The existing0055
local dimension is nonnegative, because its minimum is attained on an open
containing the given point; a closure of that singleton is irreducible.
The whole dimension is only a bound. Removing bottom and infinity then gives
an equality with a natural number for the same point-local dimension.
The canonical actual tensor-fibre point and actual affine-chart comparison
transport that equality back to the original f.fiber(f x)/f.asFiber x.

This is a new source-only mathematical producer using selected native431 and
already source-reviewed parents. It introduces no new dimension definition,
axiom or desired-result premise. Lean/native/kernel checking is pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry TopologicalSpace

universe u

namespace CodexAIGC.Stacks.FiniteLocalFibreDimension431

/-- A local dimension at a genuine point is nonnegative: its minimizing
neighbourhood contains that point, whose singleton closure is irreducible. -/
private theorem localDimension_nonneg {T : Type*} [TopologicalSpace T] (x : T) :
    0 ≤ AffineModules.topologicalKrullDimAt T x := by
  obtain ⟨U, hxU, _, hdim⟩ := (AffineModules.topologicalKrullDimAt_isLeast x).1
  rw [hdim]
  letI : Nonempty (TopologicalSpace.IrreducibleCloseds ↥U) :=
    ⟨⟨closure ({(⟨x, hxU⟩ : ↥U)} : Set ↥U),
      isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- A nonnegative extended dimension bounded by a natural is itself exactly
some natural. This does not replace the point-local dimension by its bound. -/
private theorem exists_nat_of_nonneg_le_nat (d : WithBot ℕ∞) (m : ℕ)
    (h0 : 0 ≤ d) (hm : d ≤ (m : WithBot ℕ∞)) :
    ∃ n : ℕ, d = (n : WithBot ℕ∞) := by
  have hbot : d ≠ ⊥ := ne_of_gt
    (lt_of_lt_of_le (WithBot.bot_lt_coe (0 : ℕ∞)) h0)
  obtain ⟨e, rfl⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have he : e ≤ (m : ℕ∞) := WithBot.coe_le_coe.mp hm
  have htop : e ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top m) he
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp htop
  exact ⟨n, rfl⟩

/-- At every actual point of a finite-type algebra over a field, the same0055
point-local dimension has a natural-number value. Nontriviality is proved from
that actual prime, not imposed as a premise. -/
theorem exists_nat_localDimension_of_finiteType
    (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (z : PrimeSpectrum A) :
    ∃ n : ℕ, AffineModules.topologicalKrullDimAt (PrimeSpectrum A) z =
      (n : WithBot ℕ∞) := by
  letI : Nontrivial A := ⟨⟨0, 1, fun h =>
    z.isPrime.one_notMem (h ▸ z.asIdeal.zero_mem)⟩⟩
  obtain ⟨m, φ, hφinj, hφfin⟩ := exists_finite_inj_algHom_of_fg K A
  have hwhole : topologicalKrullDim (PrimeSpectrum A) = (m : WithBot ℕ∞) := by
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
      RelativeDimensionNormalization431.ringKrullDim_eq_of_finite_injective
        φ.toRingHom hφfin hφinj,
      MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have hle := AffineModules.topologicalKrullDimAt_le_topologicalKrullDim z
  rw [hwhole] at hle
  exact exists_nat_of_nonneg_le_nat _ m (localDimension_nonneg z) hle

/-- For the original R-algebra and original prime q, take the actual canonical
point in kappa(q under R) tensor[R] A. Its field-finite-type algebra comes from
native tensor base change, and its local dimension is the original relative
dimension at that very q. -/
theorem exists_nat_relativeDimensionAt_of_finiteType
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (q : Ideal A) [q.IsPrime] :
    ∃ n : ℕ, RelativeDimension431.relativeDimensionAt R q = (n : WithBot ℕ∞) := by
  let p : Ideal R := q.comap (algebraMap R A)
  letI : p.IsPrime := by dsimp [p]; infer_instance
  letI : Algebra.FiniteType p.ResidueField (p.Fiber A) := inferInstance
  obtain ⟨n, hn⟩ := exists_nat_localDimension_of_finiteType p.ResidueField (p.Fiber A)
    (RelativeDimensionCanonicalFiber431.canonicalFiberPoint R A q)
  exact ⟨n, (RelativeDimensionCanonicalFiber431.relativeDimensionAt_eq_canonicalFiberPoint
    R A q).trans hn⟩

/-- For any locally finite type morphism and its original point x, the actual
scheme-theoretic fibre local dimension at asFiber x equals a natural number.
No property of the base besides being a scheme is imposed. -/
theorem exists_topologicalKrullDimAt_fiber_eq_nat {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (x : X) :
    ∃ n : ℕ, AffineModules.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = n := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU : V ≤ f ⁻¹ᵁ U⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (f ⁻¹ᵁ U).2
  have hft : (f.appLE U V hVU).hom.FiniteType := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  obtain ⟨n, hn⟩ := exists_nat_relativeDimensionAt_of_finiteType Γ(S, U) Γ(X, V)
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  exact ⟨n, (Flatness.topologicalKrullDimAt_fiber_asFiber_eq_relativeDimensionAt
    f hU hV hVU hxV).trans hn⟩

end CodexAIGC.Stacks.FiniteLocalFibreDimension431

#print axioms CodexAIGC.Stacks.FiniteLocalFibreDimension431.exists_nat_localDimension_of_finiteType
#print axioms CodexAIGC.Stacks.FiniteLocalFibreDimension431.exists_nat_relativeDimensionAt_of_finiteType
#print axioms CodexAIGC.Stacks.FiniteLocalFibreDimension431.exists_topologicalKrullDimAt_fiber_eq_nat
