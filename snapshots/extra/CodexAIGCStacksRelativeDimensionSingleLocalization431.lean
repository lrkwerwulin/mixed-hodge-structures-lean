import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RingHom.QuasiFinite
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Algebra.Tower

/-!
SPDX-License-Identifier: Apache-2.0

The genuine final single-localization step of fixed-c496 00QE, from the
complete `exists_g_phi` proof in RelativeDimension/QuasiFinite.lean (e788bac).
The input is the earlier polynomial-algebra action on S[1/g1], its real
R-scalar tower, and a quasi-finite second localization.  The output is an
actual ring map into S[1/g] for one g of the original S outside the original q,
with original R-compatibility, finite type and quasi-finiteness all retained.

Native431 `Away.of_associated` and `Away.mul'` prove the product-localization
instance directly, replacing the primary's manual localization-axiom proof.
The equivalence is first an actual S-algebra equivalence.  The polynomial
action is explicitly transported along it, and its R-compatibility is proved;
no different algebra structures are assumed definitionally equal.

Source-only draft.  This internal Step E input is to be supplied by the
separate preceding residue-field/quasi-finite-locus chain.  It does not assert
that chain or all of00QE/0520/057K/057L complete.  No native acceptance is claimed.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.Stacks.RelativeDimensionSingleLocalization431

/-- Merge the actual two localizations into a single principal localization
of the original S, producing the original R-compatible polynomial map with
both finiteness properties.  The final g or final map is not an input. -/
theorem exists_g_phi
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (q : PrimeSpectrum S) (n : ℕ) (g₁ : S) (hg1q : g₁ ∉ q.asIdeal)
    (instB : Algebra (MvPolynomial (Fin n) R) (Localization.Away g₁))
    (htower : IsScalarTower R (MvPolynomial (Fin n) R) (Localization.Away g₁))
    (r : Localization.Away g₁)
    (hr : r ∉ q.asIdeal.map (algebraMap S (Localization.Away g₁)))
    (hqf : Algebra.QuasiFinite (MvPolynomial (Fin n) R) (Localization.Away r)) :
    ∃ (g : S), g ∉ q.asIdeal ∧
      ∃ (φ : MvPolynomial (Fin n) R →+* Localization.Away g),
        φ.comp (algebraMap R (MvPolynomial (Fin n) R)) = algebraMap R (Localization.Away g) ∧
        φ.FiniteType ∧ φ.QuasiFinite := by
  classical
  letI := instB
  letI := htower
  obtain ⟨⟨s, m⟩, hmk⟩ := IsLocalization.mk'_surjective (Submonoid.powers g₁) r
  have hunit : IsUnit (IsLocalization.mk' (Localization.Away g₁) (1 : S) m) := by
    apply IsUnit.of_mul_eq_one (b := algebraMap S (Localization.Away g₁) (m : S))
    rw [IsLocalization.mk'_spec]
    simp
  have hru : r = algebraMap S (Localization.Away g₁) s *
      IsLocalization.mk' (Localization.Away g₁) 1 m := by
    rw [← hmk, IsLocalization.mk'_eq_mul_mk'_one]
  have hassoc : Associated r (algebraMap S (Localization.Away g₁) s) := by
    rw [hru]
    exact associated_mul_unit_left _ _ hunit
  have hsq : s ∉ q.asIdeal := by
    intro hs
    apply hr
    rw [hru]
    exact (q.asIdeal.map (algebraMap S (Localization.Away g₁))).mul_mem_right _
      (Ideal.mem_map_of_mem _ hs)
  have hgq : g₁ * s ∉ q.asIdeal := by
    intro h
    exact (q.isPrime.mem_or_mem h).elim hg1q hsq

  -- These are the original localization scalar actions, with their actual
  -- composition equations, before transporting any polynomial action.
  haveI : IsScalarTower S (Localization.Away g₁) (Localization.Away r) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R (Localization.Away g₁) (Localization.Away r) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (MvPolynomial (Fin n) R) (Localization.Away g₁)
      (Localization.Away r) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R S (Localization.Away r) :=
    IsScalarTower.to₁₂₄ R S (Localization.Away g₁) (Localization.Away r)
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) (Localization.Away r) :=
    IsScalarTower.to₁₂₄ R (MvPolynomial (Fin n) R) (Localization.Away g₁) (Localization.Away r)
  haveI : IsLocalization.Away (algebraMap S (Localization.Away g₁) s)
      (Localization.Away r) := IsLocalization.Away.of_associated hassoc
  haveI : IsLocalization.Away (g₁ * s) (Localization.Away r) :=
    IsLocalization.Away.mul' (Localization.Away g₁) (Localization.Away r) g₁ s
  let e0 : Localization.Away r ≃ₐ[S] Localization.Away (g₁ * s) :=
    IsLocalization.algEquiv (Submonoid.powers (g₁ * s))
      (Localization.Away r) (Localization.Away (g₁ * s))

  -- Transport the actual polynomial map; the target's original R- and
  -- S-algebra actions remain in use and compatibility is proved below.
  letI : Algebra (MvPolynomial (Fin n) R) (Localization.Away (g₁ * s)) :=
    (e0.toRingHom.comp (algebraMap (MvPolynomial (Fin n) R) (Localization.Away r))).toAlgebra
  let e : Localization.Away r ≃ₐ[MvPolynomial (Fin n) R] Localization.Away (g₁ * s) :=
    { e0.toRingEquiv with commutes' := fun _ => rfl }
  haveI : IsScalarTower R S (Localization.Away (g₁ * s)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R (MvPolynomial (Fin n) R) (Localization.Away (g₁ * s)) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap R (Localization.Away (g₁ * s)) x =
        e0 (algebraMap (MvPolynomial (Fin n) R) (Localization.Away r)
          (algebraMap R (MvPolynomial (Fin n) R) x))
      rw [← IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) (Localization.Away r) x]
      exact ((e0.restrictScalars R).commutes x).symm
  haveI : Algebra.FiniteType R (Localization.Away (g₁ * s)) := inferInstance
  refine ⟨g₁ * s, hgq,
    algebraMap (MvPolynomial (Fin n) R) (Localization.Away (g₁ * s)), ?_, ?_, ?_⟩
  · exact (IsScalarTower.algebraMap_eq R (MvPolynomial (Fin n) R)
      (Localization.Away (g₁ * s))).symm
  · exact RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.of_restrictScalars_finiteType R (MvPolynomial (Fin n) R)
        (Localization.Away (g₁ * s)))
  · exact RingHom.quasiFinite_algebraMap.mpr ((Algebra.QuasiFinite.iff_of_algEquiv e).mp hqf)

end CodexAIGC.Stacks.RelativeDimensionSingleLocalization431

#print axioms CodexAIGC.Stacks.RelativeDimensionSingleLocalization431.exists_g_phi
