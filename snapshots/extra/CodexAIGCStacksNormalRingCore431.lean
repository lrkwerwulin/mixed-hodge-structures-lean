import Mathlib.RingTheory.LocalProperties.IntegrallyClosed
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
SPDX-License-Identifier: Apache-2.0

The actual fixed-c496 normal-ring definition and its closed basic API.
All prime localizations, ring maps and normal-domain fields are original.
This is source-only groundwork for the normal-scheme part of057J.
-/

noncomputable section
set_option autoImplicit false

def IsNormalRing (R : Type*) [CommRing R] : Prop :=
  ∀ (p : Ideal R) [p.IsPrime],
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)

/-- A ring is normal exactly when its localizations at primes are integrally closed domains. -/
theorem isNormalRing_iff {R : Type*} [CommRing R] :
    IsNormalRing R ↔ ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
  Iff.rfl

/-! ### Basic API for normal rings -/

/-- Being an integrally closed domain transfers along a ring isomorphism. -/
private theorem isDomain_and_isIntegrallyClosed_of_ringEquiv {A B : Type*} [CommRing A]
    [CommRing B] (e : A ≃+* B) [IsDomain A] [IsIntegrallyClosed A] :
    IsDomain B ∧ IsIntegrallyClosed B :=
  ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

/-- A localization of `R` at a prime `p` is a normal domain when `R` is a normal ring. -/
theorem IsNormalRing.atPrime {R : Type*} [CommRing R] (h : IsNormalRing R) (p : Ideal R)
    [p.IsPrime] (T : Type*) [CommRing T] [Algebra R T] [IsLocalization.AtPrime T p] :
    IsDomain T ∧ IsIntegrallyClosed T := by
  obtain ⟨_, _⟩ := isNormalRing_iff.mp h p
  exact isDomain_and_isIntegrallyClosed_of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) T).toRingEquiv

/-- Normality transports along a ring isomorphism. -/
theorem IsNormalRing.congr {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B)
    (h : IsNormalRing A) : IsNormalRing B := by
  refine isNormalRing_iff.mpr @fun q hq => ?_
  have hp : (q.comap (e : A →+* B)).IsPrime := hq.comap _
  have hmap : (q.comap (e : A →+* B)).primeCompl.map (e : A ≃+* B).toMonoidHom = q.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, Ideal.mem_comap, Subsemigroup.mem_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun hx => ⟨e.symm x, by simpa using hx, by simp⟩
  obtain ⟨_, _⟩ := isNormalRing_iff.mp h (q.comap (e : A →+* B))
  exact isDomain_and_isIntegrallyClosed_of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime (q.comap (e : A →+* B)))
      (Localization.AtPrime q) e hmap)

/-- A localization of a normal ring is a normal ring. -/
theorem IsNormalRing.isLocalization {R : Type*} [CommRing R] (h : IsNormalRing R)
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S] :
    IsNormalRing S := by
  refine isNormalRing_iff.mpr @fun q hq => ?_
  have : (q.comap (algebraMap R S)).IsPrime := hq.comap _
  have : IsLocalization.AtPrime (Localization.AtPrime q) (q.comap (algebraMap R S)) :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ _
  exact h.atPrime (q.comap (algebraMap R S)) (Localization.AtPrime q)

/-- A normal ring which is local is a normal domain. -/
theorem IsNormalRing.of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    (h : IsNormalRing R) : IsDomain R ∧ IsIntegrallyClosed R := by
  have : IsLocalization.AtPrime R (IsLocalRing.maximalIdeal R) :=
    IsLocalization.self fun x hx => IsLocalRing.notMem_maximalIdeal.mp hx
  exact h.atPrime (IsLocalRing.maximalIdeal R) R

/-- A normal domain is a normal ring: Definition 0309 implies Definition 00GV. -/
theorem IsNormalRing.of_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] : IsNormalRing R := isNormalRing_iff.mpr fun p _ =>
  ⟨IsLocalization.isDomain_of_local_atPrime ‹p.IsPrime›,
    isIntegrallyClosed_of_isLocalization (S := Localization.AtPrime p) (M := p.primeCompl)
      p.primeCompl_le_nonZeroDivisors⟩

/-- A normal ring is reduced. -/
theorem IsNormalRing.isReduced {R : Type*} [CommRing R] (h : IsNormalRing R) : IsReduced R := by
  apply isReduced_ofLocalizationMaximal
  intro m hm
  have := (isNormalRing_iff.mp h m).1
  infer_instance

#print axioms IsNormalRing
#print axioms isNormalRing_iff
#print axioms IsNormalRing.atPrime
#print axioms IsNormalRing.congr
#print axioms IsNormalRing.isLocalization
#print axioms IsNormalRing.of_isLocalRing
#print axioms IsNormalRing.of_isIntegrallyClosed
#print axioms IsNormalRing.isReduced
