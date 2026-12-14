import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Tactic.ByContra

/-!
SPDX-License-Identifier: Apache-2.0

The closed first part of fixed-c496 MinimalPrimes/Reduced: the original
prime localizations of a reduced ring are fields; the actual product map
is injective; and zero divisors are the union of the original minimal primes.
All statement heads, their original section variables and proof bodies are
retained. Only Stacks/EGA annotation packaging is omitted. There is no new
Noetherian, finite-minimal-primes, regular or normality hypothesis.
The compact-open00EV suffix is outside this cut. This source is a genuine
input to02LX and030C, not the completed normal decomposition or057J/057K.
-/

noncomputable section
set_option autoImplicit false

variable (R : Type*) [CommSemiring R]

/-- The natural ring map `R → ∏_{p ∈ minimalPrimes R} R_p` whose components are the localizations
at each minimal prime. -/
noncomputable def localizationProdMap :
    R →+* (∀ p : minimalPrimes R, @Localization.AtPrime R _ p.1 p.2.isPrime) :=
  RingHom.pi (fun p =>
    haveI : p.val.IsPrime := p.property.isPrime
    algebraMap R (Localization.AtPrime (p.val : Ideal R)))

/-- The `p`-component of `localizationProdMap R x` is the image of `x` in `R_p`. -/
@[simp]
theorem localizationProdMap_apply (x : R) (p : minimalPrimes R) :
    haveI := p.2.isPrime
    localizationProdMap R x p = algebraMap R (Localization.AtPrime p.1) x :=
  rfl

/-- The set of zero divisors of `R`: elements `x` with `x * y = 0` for some nonzero `y`. -/
def zeroDivisorSet : Set R := { x : R | ∃ y : R, y ≠ 0 ∧ x * y = 0 }

variable {R} in
/-- Membership in the set of zero divisors is witnessed by a nonzero annihilated element. -/
theorem mem_zeroDivisorSet {x : R} : x ∈ zeroDivisorSet R ↔ ∃ y, y ≠ 0 ∧ x * y = 0 := Iff.rfl

/-! ## Auxiliary facts about minimal primes -/

/-- The nilradical of a commutative semiring equals the infimum of its minimal prime ideals. -/
lemma nilradical_eq_sInf_minimalPrimes :
    nilradical R = sInf (minimalPrimes R) := by
  rw [nilradical_eq_sInf]
  refine le_antisymm (le_sInf fun p hp ↦ sInf_le hp.isPrime) (le_sInf fun p hp ↦ ?_)
  have : p.IsPrime := hp
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ p)
  exact (sInf_le hq).trans hqp

/-- In a reduced commutative semiring, the infimum of all minimal primes is `⊥`. -/
lemma sInf_minimalPrimes_eq_bot [IsReduced R] :
    sInf (minimalPrimes R) = (⊥ : Ideal R) :=
  (nilradical_eq_sInf_minimalPrimes R).symm.trans (nilradical_eq_zero R)

/-- An element of a reduced commutative semiring is zero iff it lies in every minimal prime. -/
lemma eq_zero_iff_mem_all_minimalPrimes [IsReduced R] (x : R) :
    x = 0 ↔ ∀ p ∈ minimalPrimes R, x ∈ p := by
  refine ⟨fun hx p _ ↦ hx ▸ p.zero_mem, fun hx ↦ ?_⟩
  have hmem : x ∈ sInf (minimalPrimes R) := Submodule.mem_sInf.mpr hx
  rwa [sInf_minimalPrimes_eq_bot, Ideal.mem_bot] at hmem

/-! ## Localizing at a minimal prime gives a field -/

/-- For a minimal prime `p`, the localization `Localization.AtPrime p` has Krull dimension at most
`0`. -/
lemma krullDimLE_localization_atPrime_minimal
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    Ring.KrullDimLE 0 (Localization.AtPrime p) :=
  have := hp.isPrime
  .of_isLocalization p hp _

/-- The localization of a reduced ring at a minimal prime is a field. -/
lemma isField_localizationAtPrime_of_minimal (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    haveI : p.IsPrime := hp.isPrime
    IsField (Localization.AtPrime p) := by
  have := hp.isPrime
  have := krullDimLE_localization_atPrime_minimal R p hp
  exact Ring.KrullDimLE.isField_of_isReduced

/-! ## Computing the kernel of `R → R_p` -/

/-- The image of `x : R` in `Localization.AtPrime p` is zero iff some `s ∉ p` annihilates `x` in
`R`. -/
lemma algebraMap_eq_zero_iff_atPrime
    (p : Ideal R) [p.IsPrime] (x : R) :
    (algebraMap R (Localization.AtPrime p)) x = 0 ↔
      ∃ s : p.primeCompl, (s : R) * x = 0 :=
  IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) x

/-- For a reduced ring and a minimal prime `p`, every element of `p` maps to zero in
`Localization.AtPrime p`. -/
lemma algebraMap_eq_zero_of_mem_minimalPrime (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    haveI : p.IsPrime := hp.isPrime
    (algebraMap R (Localization.AtPrime p)) x = 0 := by
  have := hp.isPrime
  have hField := isField_localizationAtPrime_of_minimal R p hp
  by_contra hne
  obtain ⟨b, hb⟩ := hField.mul_inv_cancel hne
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime p) p x).mp
    ⟨⟨_, b, hb, (hField.mul_comm _ _).trans hb⟩, rfl⟩ hx

/-- Conversely, if `s * x = 0` and `s ∉ p` with `p` prime, then `x ∈ p`. -/
lemma mem_prime_of_smul_eq_zero
    (p : Ideal R) [hp : p.IsPrime] (x s : R) (hs : s ∉ p) (h : s * x = 0) :
    x ∈ p :=
  (hp.mem_or_mem (h ▸ p.zero_mem : s * x ∈ p)).resolve_left hs

/-! ## Reduced rings embed into products of fields -/

/-- The map `R → ∏_{p minimal} R_p` from a reduced commutative ring to the product of localizations
at minimal primes is injective. -/
theorem localizationProdMap_injective (R : Type*) [CommRing R] [IsReduced R] :
    Function.Injective (localizationProdMap R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine (eq_zero_iff_mem_all_minimalPrimes R x).mpr fun p hp ↦ ?_
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp (by simpa using congrFun hx ⟨p, hp⟩)
  exact mem_prime_of_smul_eq_zero R p x s s.property hs

/-- A reduced commutative ring embeds into a product of fields, indexed by a type in the universe
of `R`. -/
theorem exists_injective_ringHom_pi_field.{u} {R : Type u} [CommRing R]
    [IsReduced R] :
    ∃ (ι : Type u) (K : ι → Type u) (_ : ∀ i, Field (K i))
      (f : R →+* (∀ i, K i)), Function.Injective f :=
  ⟨(minimalPrimes R : Type u),
    fun p => @Localization.AtPrime R _ p.val p.property.isPrime,
    (fun p =>
      have : p.val.IsPrime := p.property.isPrime
      (isField_localizationAtPrime_of_minimal R p.val p.property).toField),
    localizationProdMap R, localizationProdMap_injective R⟩

/-! ## Zero divisors are the union of minimal primes -/

/-- For a reduced commutative ring, every element of every minimal prime is a zero divisor. -/
lemma mem_minimalPrime_imp_zeroDivisor (R : Type*) [CommRing R] [IsReduced R]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) (x : R) (hx : x ∈ p) :
    x ∈ zeroDivisorSet R := by
  have := hp.isPrime
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p x).mp
    (algebraMap_eq_zero_of_mem_minimalPrime R p hp x hx)
  exact mem_zeroDivisorSet.mpr
    ⟨s, fun h0 ↦ s.property (h0 ▸ p.zero_mem), (mul_comm _ _).trans hs⟩

/-- For a reduced commutative semiring, every zero divisor lies in some minimal prime. -/
lemma zeroDivisor_imp_mem_minimalPrime [IsReduced R]
    (x : R) (hx : x ∈ zeroDivisorSet R) :
    ∃ p ∈ minimalPrimes R, x ∈ p := by
  obtain ⟨y, hy, hxy⟩ := mem_zeroDivisorSet.mp hx
  obtain ⟨p, hp, hyp⟩ : ∃ p ∈ minimalPrimes R, y ∉ p := by
    by_contra! hall
    exact hy ((eq_zero_iff_mem_all_minimalPrimes R y).mpr hall)
  have := hp.isPrime
  exact ⟨p, hp, mem_prime_of_smul_eq_zero R p x y hyp ((mul_comm _ _).trans hxy)⟩

/-- The union of the minimal primes of a reduced commutative ring equals its set of zero
divisors. -/
theorem iUnion_minimalPrimes_eq_zeroDivisors (R : Type*) [CommRing R] [IsReduced R] :
    (⋃ p ∈ minimalPrimes R, (p : Set R)) = zeroDivisorSet R := by
  ext x
  simp only [Set.mem_iUnion₂, SetLike.mem_coe, exists_prop]
  exact ⟨fun ⟨p, hp, hxp⟩ ↦ mem_minimalPrime_imp_zeroDivisor R p hp x hxp,
    zeroDivisor_imp_mem_minimalPrime R x⟩

#print axioms localizationProdMap
#print axioms localizationProdMap_apply
#print axioms zeroDivisorSet
#print axioms mem_zeroDivisorSet
#print axioms nilradical_eq_sInf_minimalPrimes
#print axioms sInf_minimalPrimes_eq_bot
#print axioms eq_zero_iff_mem_all_minimalPrimes
#print axioms krullDimLE_localization_atPrime_minimal
#print axioms isField_localizationAtPrime_of_minimal
#print axioms algebraMap_eq_zero_iff_atPrime
#print axioms algebraMap_eq_zero_of_mem_minimalPrime
#print axioms mem_prime_of_smul_eq_zero
#print axioms localizationProdMap_injective
#print axioms exists_injective_ringHom_pi_field
#print axioms mem_minimalPrime_imp_zeroDivisor
#print axioms zeroDivisor_imp_mem_minimalPrime
#print axioms iUnion_minimalPrimes_eq_zeroDivisors
