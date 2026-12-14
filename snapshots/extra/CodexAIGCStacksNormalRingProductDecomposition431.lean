import CodexAIGCStacksIntegralProduct431
import CodexAIGCStacksNormalRingProduct431
import CodexAIGCStacksTotalFractionProduct431
import CodexAIGCStacksNormalRingTotalFraction431
import Mathlib.RingTheory.Localization.Pi
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Ring

/-!
Actual fixed-c496 product proof source at Mathlib fab/Lean431.
Source-only draft: independent parent reviews are acceptance dependencies, not result hypotheses.
No regular/Serre/Noetherian or desired decomposition assumption is added.
-/

universe u

theorem nonZeroDivisors_pi {ι : Type*} {A : ι → Type*} [∀ i, MonoidWithZero (A i)] :
    nonZeroDivisors (∀ i, A i) = Submonoid.pi Set.univ fun i => nonZeroDivisors (A i) := by
  classical
  ext x
  simp only [Submonoid.mem_pi, Set.mem_univ, forall_const, mem_nonZeroDivisors_iff]
  refine ⟨fun h i => ⟨fun c hc => ?_, fun c hc => ?_⟩, fun h =>
    ⟨fun z hz => funext fun i => (h i).1 (z i) (congrFun hz i),
      fun z hz => funext fun i => (h i).2 (z i) (congrFun hz i)⟩⟩
  · have hs : x * Pi.single i c = 0 := by rw [← Pi.single_mul_right, hc, Pi.single_zero]
    simpa using congrFun (h.1 _ hs) i
  · have hs : Pi.single i c * x = 0 := by rw [← Pi.single_mul_left, hc, Pi.single_zero]
    simpa using congrFun (h.2 _ hs) i

/-- A product of total rings of fractions is a total ring of fractions of the product. -/

instance isFractionRing_pi {ι : Type*} {A K : ι → Type*}
    [∀ i, CommSemiring (A i)] [∀ i, CommSemiring (K i)]
    [∀ i, Algebra (A i) (K i)] [∀ i, IsFractionRing (A i) (K i)] :
    IsFractionRing (∀ i, A i) (∀ i, K i) := by
  rw [IsFractionRing, nonZeroDivisors_pi]
  infer_instance

/-- A finite product of rings is integrally closed in its total ring of fractions if and only if
each factor is. This is Stacks Tag `0CY9` for the total rings of fractions. -/

theorem isIntegrallyClosed_pi_iff {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, CommRing (A i)] :
    IsIntegrallyClosed (∀ i, A i) ↔ ∀ i, IsIntegrallyClosed (A i) := by
  rw [isIntegrallyClosed_iff_isIntegrallyClosedIn (∀ i, FractionRing (A i))]
  exact IsIntegralClosure.pi_iff

/-! ### Comaximality of the minimal primes -/

/-- If `r` dies in `R_𝔭` then `r ∈ 𝔭`: some `s ∉ 𝔭` annihilates `r`, and `𝔭` is prime. -/

private theorem mem_of_algebraMap_atPrime_eq_zero {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] {r : R} (h : algebraMap R (Localization.AtPrime p) r = 0) : r ∈ p := by
  obtain ⟨s, hs⟩ := (algebraMap_eq_zero_iff_atPrime R p r).mp h
  exact mem_prime_of_smul_eq_zero R p r s (Ideal.mem_primeCompl_iff.mp s.2) hs

/-- If `R` is integrally closed in a product `∏ₖ R_{qₖ}` of localizations at primes, then `q i`
and `q j` are comaximal for `i ≠ j`. The `i`-th idempotent `Pi.single i 1` of the product is a
root of `X² - X`, hence integral over `R`, hence of the form `algebraMap R _ r`; comparing
components, `r ∈ q j` while `1 - r ∈ q i`, and `(1 - r) + r = 1`.

Neither finiteness of the index type nor injectivity of `q` is used. -/

private theorem isCoprime_of_isIntegrallyClosedIn_pi {R : Type*} [CommRing R] {ι : Type*}
    (q : ι → Ideal R) [∀ i, (q i).IsPrime]
    [IsIntegrallyClosedIn R (∀ k, Localization.AtPrime (q k))] {i j : ι} (hij : i ≠ j) :
    IsCoprime (q i) (q j) := by
  classical
  set e : ∀ k, Localization.AtPrime (q k) := Pi.single i 1
  have he : IsIdempotentElem e := by
    rw [IsIdempotentElem]
    funext k
    rcases eq_or_ne k i with rfl | hk
    · simp [e]
    · simp [e, Pi.single_eq_of_ne hk]
  have hint : IsIntegral R e := IsIdempotentElem.isIntegral he
  obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hint
  have hcomp : ∀ k, algebraMap R (Localization.AtPrime (q k)) r
      = e k := fun k => congrFun hr k
  refine Ideal.isCoprime_iff_exists.mpr ⟨1 - r, ?_, r, ?_, by ring⟩
  · exact mem_of_algebraMap_atPrime_eq_zero _ (by rw [map_sub, map_one, hcomp i]; simp [e])
  · exact mem_of_algebraMap_atPrime_eq_zero _
      (by rw [hcomp j]; simp [e, Pi.single_eq_of_ne (Ne.symm hij)])

/-- **Stacks Tag `02LX`** for an arbitrary finite indexing of the minimal primes: if `q`
enumerates the minimal primes of a reduced ring `R` without repetition, then `∏ᵢ R_{qᵢ}` is a
total ring of fractions of `R`. The hypothesis of `02LX` that the minimal primes cover the
zerodivisors is automatic for a reduced ring, by Tag `00EW`. -/

private theorem pairwise_isCoprime_minimalPrimes {R : Type u} [CommRing R] [IsReduced R]
    (hR : (minimalPrimes R).Finite) [IsIntegrallyClosed R] :
    Pairwise (Function.onFun IsCoprime fun p : minimalPrimes R => (p : Ideal R)) := by
  have hfin : Finite (minimalPrimes R) := hR
  have hprime : ∀ p : minimalPrimes R, (p : Ideal R).IsPrime := fun p => p.2.1.1
  have : IsLocalization (nonZeroDivisors R)
      (∀ p : minimalPrimes R, Localization.AtPrime (p : Ideal R)) :=
    isLocalization_pi_localization_atPrime _ (fun p => p.2) Subtype.val_injective
      fun p hp => ⟨⟨p, hp⟩, rfl⟩
  have : IsIntegrallyClosedIn R (∀ p : minimalPrimes R, Localization.AtPrime (p : Ideal R)) :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn _).mp ‹IsIntegrallyClosed R›
  exact fun p p' hpp' => isCoprime_of_isIntegrallyClosedIn_pi _ hpp'

/-- Chinese remainder theorem for the minimal primes: if the minimal primes of a reduced ring
with finitely many of them are pairwise comaximal, then `R → ∏_𝔭 R/𝔭` is bijective. Injectivity
is where `IsReduced R` enters: the minimal primes intersect in `0`. -/

private theorem bijective_pi_quotient_mk_minimalPrimes {R : Type u} [CommRing R] [IsReduced R]
    (hR : (minimalPrimes R).Finite)
    (hcop : Pairwise (Function.onFun IsCoprime fun p : minimalPrimes R => (p : Ideal R))) :
    Function.Bijective
      (RingHom.pi fun p : minimalPrimes R => Ideal.Quotient.mk (p : Ideal R)) := by
  have hfin : Finite (minimalPrimes R) := hR
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun x => ?_⟩
  · rw [eq_zero_iff_mem_all_minimalPrimes R]
    intro p hp
    simpa [RingHom.pi_apply, Ideal.Quotient.eq_zero_iff_mem] using congrFun hx ⟨p, hp⟩
  · obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hcop x
    exact ⟨r, funext hr⟩

/-! ### Normality is invariant under isomorphism -/

/-- Normality of a ring (Stacks Tag `00GV`) is invariant under ring isomorphism: a prime `𝔭` of
`R` is the contraction of a prime of `S`, and the two localizations agree. -/

private theorem isNormalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (h : IsNormalRing S) : IsNormalRing R := by
  intro p _
  obtain ⟨hd, hi⟩ := h (p.comap (e.symm : S →+* R))
  let f : Localization.AtPrime p ≃+* Localization.AtPrime (p.comap (e.symm : S →+* R)) :=
    Localization.localRingEquiv p _ e (Ideal.comap_of_equiv e).symm
  exact ⟨Function.Injective.isDomain f f.injective, IsIntegrallyClosed.of_equiv f.symm⟩

/-! ### The theorem -/

/-- **Stacks 030C.** Let `R` be a reduced ring with finitely many minimal primes. Then the
following are equivalent: (1) `R` is a normal ring, i.e. all its localizations at primes are
normal domains; (2) `R` is integrally closed in its total ring of fractions; (3) `R` is a finite
product of normal domains; (4) the canonical map from `R` to the product of the quotients `R/𝔭`
by its minimal primes is bijective and each such quotient is integrally closed. -/

theorem isIntegrallyClosed_tfae_of_finite_minimalPrimes {R : Type u} [CommRing R]
    [IsReduced R] (hR : (minimalPrimes R).Finite) :
    List.TFAE
      [ ∀ (p : Ideal R) [p.IsPrime],
          IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p),
        IsIntegrallyClosed R,
        ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, CommRing (A i)),
          (∀ i, IsDomain (A i)) ∧ (∀ i, IsIntegrallyClosed (A i)) ∧
            Nonempty (R ≃+* ∀ i, A i),
        (∀ p ∈ minimalPrimes R, IsIntegrallyClosed (R ⧸ p)) ∧
          Function.Bijective
            (RingHom.pi fun p : minimalPrimes R => Ideal.Quotient.mk (p : Ideal R)) ] := by
  have hfin : Finite (minimalPrimes R) := hR
  have hprime : ∀ p : minimalPrimes R, (p : Ideal R).IsPrime := fun p => p.2.1.1
  tfae_have 1 → 2 := fun h => (isNormalRing_iff.mpr h).isIntegrallyClosed
  tfae_have 2 → 4 := by
    intro h
    have hbij := bijective_pi_quotient_mk_minimalPrimes hR (pairwise_isCoprime_minimalPrimes hR)
    refine ⟨fun p hp => ?_, hbij⟩
    have hic : IsIntegrallyClosed (∀ p : minimalPrimes R, R ⧸ (p : Ideal R)) :=
      IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ hbij)
    exact (isIntegrallyClosed_pi_iff _).mp hic ⟨p, hp⟩
  tfae_have 4 → 3 := by
    rintro ⟨h1, h2⟩
    set ε := Finite.equivFin (minimalPrimes R)
    refine ⟨Nat.card (minimalPrimes R), fun k => R ⧸ ((ε.symm k : minimalPrimes R) : Ideal R),
      fun k => inferInstance, fun k => inferInstance, fun k => h1 _ (ε.symm k).2, ⟨?_⟩⟩
    exact (RingEquiv.ofBijective _ h2).trans
      (RingEquiv.piCongrLeft (fun p : minimalPrimes R => R ⧸ (p : Ideal R)) ε.symm).symm
  tfae_have 3 → 1 := by
    rintro ⟨n, A, hcr, hdom, hic, ⟨e⟩⟩
    have hn : ∀ k, IsNormalRing (A k) := by
      intro k p hp
      have : IsDomain (A k) := hdom k
      have : IsIntegrallyClosed (A k) := hic k
      exact ⟨inferInstance, isIntegrallyClosed_of_isLocalization (R := A k)
        (S := Localization.AtPrime p) p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
    exact isNormalRing_of_ringEquiv (S := ∀ i, A i) e (isNormalRing_pi hn)
  tfae_finish

#print axioms nonZeroDivisors_pi
#print axioms isFractionRing_pi
#print axioms isIntegrallyClosed_pi_iff
#print axioms isIntegrallyClosed_tfae_of_finite_minimalPrimes
