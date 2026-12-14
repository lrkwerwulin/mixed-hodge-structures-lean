import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
SPDX-License-Identifier: Apache-2.0

The exact-number-of-variables part of fixed-c496 Stacks 00QE.
The native431 Noether-normalization theorem initially supplies some number m.
Going-up and integral incomparability compare the actual prime chains, so a
finite injective map preserves ringKrullDim.  The polynomial-ring dimension
formula then proves m = n before the map is returned with literal domain
MvPolynomial (Fin n) K.  No dimension equality for m is assumed.

The two integral-chain proofs reuse the genuine proof bodies already ported
to 431 in CodexAIGCStacksAffineDimensionFieldExtension0815.lean; those private
declarations are not imported or treated as public aliases.  The field and
algebra in the conclusion are the original K and A.  The last theorem uses
the actual native fiber p.ResidueField tensor[R] A and its original scalars.

This source-only packet does not establish all of 00QE, denominator clearing,
quasi-finiteness, 0520 or 057K/057L.  No kernel/native acceptance is claimed.
-/

noncomputable section
set_option autoImplicit false

open Order TopologicalSpace

namespace CodexAIGC.Stacks.RelativeDimensionNormalization431

set_option maxHeartbeats 5600000 in
private theorem dimension_le_of_integral_injective
    {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A)
    (hinj : Function.Injective φ) (hφ : φ.IsIntegral) : ringKrullDim R ≤ ringKrullDim A := by
  classical
  letI : Algebra R A := φ.toAlgebra
  letI : Algebra.IsIntegral R A := ⟨hφ⟩
  change (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim A
  apply iSup_le
  intro l
  let e := l.length
  let P (i : Fin (e + 1)) : Prop :=
    ∃ m : LTSeries (PrimeSpectrum A), m.length = i.val ∧ PrimeSpectrum.comap φ m.last = l i
  have h0 : P 0 := by
    have hbot : (⊥ : Ideal A).comap (algebraMap R A) ≤ (l 0).asIdeal := by
      intro x hx
      have hz : φ x = 0 := hx
      have he : x = 0 := hinj (hz.trans (map_zero φ).symm)
      rw [he]
      exact (l 0).asIdeal.zero_mem
    obtain ⟨Q, _, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (l 0).asIdeal ⊥ hbot
    exact ⟨RelSeries.singleton _ ⟨Q, hQ⟩, by simp, by
      simpa using PrimeSpectrum.ext hQp⟩
  have hs (i : Fin e) : P i.castSucc → P i.succ := by
    rintro ⟨m, hlen, hm⟩
    have hl := l.step i
    have hcomap : m.last.asIdeal.comap (algebraMap R A) = (l i.castSucc).asIdeal :=
      congrArg PrimeSpectrum.asIdeal hm
    have hle : m.last.asIdeal.comap (algebraMap R A) ≤ (l i.succ).asIdeal := by
      rw [hcomap]
      exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hl.le
    obtain ⟨Q, hQ, hprime, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (l i.succ).asIdeal
      m.last.asIdeal hle
    let q : PrimeSpectrum A := ⟨Q, hprime⟩
    have hq : PrimeSpectrum.comap φ q = l i.succ := PrimeSpectrum.ext hQp
    have hneq : m.last ≠ q := by
      intro h
      exact hl.ne (hm.symm.trans ((congrArg (PrimeSpectrum.comap φ) h).trans hq))
    have hlt : m.last < q := lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hQ) hneq
    exact ⟨m.snoc q hlt, by simp [hlen], by rwa [RelSeries.last_snoc]⟩
  obtain ⟨m, hlen, _⟩ := Fin.induction (motive := P) h0 hs (Fin.last e)
  change m.length = l.length at hlen
  change (l.length : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum A)
  rw [← hlen]
  exact m.length_le_krullDim

set_option maxHeartbeats 4800000 in
private theorem dimension_le_of_integral
    {R A : Type*} [CommRing R] [CommRing A] (φ : R →+* A) (hφ : φ.IsIntegral) :
    ringKrullDim A ≤ ringKrullDim R := by
  letI : Algebra R A := φ.toAlgebra
  letI : Algebra.IsIntegral R A := ⟨hφ⟩
  refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ) ?_
  intro p q hpq
  letI : p.asIdeal.IsPrime := p.isPrime
  have h : p.asIdeal < q.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr hpq
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (Ideal.IsIntegral.comap_lt_comap h)

/-- Finite injective ring maps preserve the dimensions of the actual prime
spectra.  Neither ring is assumed Noetherian or nontrivial. -/
theorem ringKrullDim_eq_of_finite_injective
    {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : f.Finite) (hinj : Function.Injective f) :
    ringKrullDim B = ringKrullDim A := by
  exact le_antisymm (dimension_le_of_integral f hf.to_isIntegral)
    (dimension_le_of_integral_injective f hinj hf.to_isIntegral)

/-- Noether normalization with exactly the prescribed number of variables.
The finite map is a map of the original K-algebras, and its module-finiteness
is with respect to the algebra structure induced by that very map. -/
theorem exists_finite_injective_normalization_of_dimension
    (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (n : ℕ)
    (hdim : topologicalKrullDim (PrimeSpectrum A) = (n : WithBot ℕ∞)) :
    ∃ g : MvPolynomial (Fin n) K →ₐ[K] A,
      Function.Injective g ∧ g.Finite := by
  have hdimRing : ringKrullDim A = (n : WithBot ℕ∞) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact hdim
  haveI : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    letI : Subsingleton A := h
    have hbot : ringKrullDim A = ⊥ := ringKrullDim_eq_bot_of_subsingleton
    rw [hdimRing] at hbot
    exact (WithBot.natCast_ne_bot n) hbot
  obtain ⟨m, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg K A
  have hpoly : ringKrullDim (MvPolynomial (Fin m) K) = (m : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have hmn : (m : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
    calc
      (m : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin m) K) := hpoly.symm
      _ = ringKrullDim A := (ringKrullDim_eq_of_finite_injective g.toRingHom hgfin hginj).symm
      _ = (n : WithBot ℕ∞) := hdimRing
  have hmnNat : m = n := ENat.coe_inj.mp (WithBot.coe_injective hmn)
  subst m
  exact ⟨g, hginj, hgfin⟩

/-- The normalization is an actual evaluation map on a literal Fin n family
of elements of the original algebra. -/
theorem exists_finite_injective_aeval_of_dimension
    (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (n : ℕ)
    (hdim : topologicalKrullDim (PrimeSpectrum A) = (n : WithBot ℕ∞)) :
    ∃ z : Fin n → A,
      Function.Injective (MvPolynomial.aeval z : MvPolynomial (Fin n) K →ₐ[K] A) ∧
        (MvPolynomial.aeval z : MvPolynomial (Fin n) K →ₐ[K] A).Finite := by
  obtain ⟨g, hginj, hgfin⟩ := exists_finite_injective_normalization_of_dimension K A n hdim
  have hgeq : (MvPolynomial.aeval (fun i : Fin n => g (MvPolynomial.X i)) :
      MvPolynomial (Fin n) K →ₐ[K] A) = g := (MvPolynomial.aeval_unique g).symm
  refine ⟨fun i => g (MvPolynomial.X i), ?_, ?_⟩
  · rw [hgeq]
    exact hginj
  · rw [hgeq]
    exact hgfin

/-- The exact normalization of the native kappa(p)-algebra p.Fiber A.
Finite type is obtained by actual tensor base change; no new Noetherian or
nontriviality assumption is imposed on the original R or A. -/
theorem exists_finite_injective_aeval_fiber_of_dimension
    (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] (p : Ideal R) [p.IsPrime] (n : ℕ)
    (hdim : topologicalKrullDim (PrimeSpectrum (p.Fiber A)) = (n : WithBot ℕ∞)) :
    ∃ z : Fin n → p.Fiber A,
      Function.Injective (MvPolynomial.aeval z :
        MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A) ∧
        (MvPolynomial.aeval z :
          MvPolynomial (Fin n) p.ResidueField →ₐ[p.ResidueField] p.Fiber A).Finite := by
  exact exists_finite_injective_aeval_of_dimension p.ResidueField (p.Fiber A) n hdim

end CodexAIGC.Stacks.RelativeDimensionNormalization431

#print axioms CodexAIGC.Stacks.RelativeDimensionNormalization431.ringKrullDim_eq_of_finite_injective
#print axioms CodexAIGC.Stacks.RelativeDimensionNormalization431.exists_finite_injective_normalization_of_dimension
#print axioms CodexAIGC.Stacks.RelativeDimensionNormalization431.exists_finite_injective_aeval_of_dimension
#print axioms CodexAIGC.Stacks.RelativeDimensionNormalization431.exists_finite_injective_aeval_fiber_of_dimension
