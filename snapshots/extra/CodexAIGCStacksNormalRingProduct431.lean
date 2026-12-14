import CodexAIGCStacksNormalRingCore431
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.ByContra

/-!
Actual fixed-c496 product proof source at Mathlib fab/Lean431.
Source-only draft: independent parent reviews are acceptance dependencies, not result hypotheses.
No regular/Serre/Noetherian or desired decomposition assumption is added.
-/

private theorem isNormalRing_pi.localRingHom_bijective
    {S P : Type*} [CommRing S] [CommRing P] (f : S →+* P)
    (hf : Function.Surjective f) (J : Ideal P) [J.IsPrime] (I : Ideal S) [I.IsPrime]
    (hcomap : I = Ideal.comap f J)
    (hker : ∀ k, f k = 0 → ∃ w ∉ I, w * k = 0) :
    Function.Bijective (Localization.localRingHom I J f hcomap) := by
  have hpre : ∀ s, f s ∈ J.primeCompl → s ∈ I.primeCompl := fun s hs hc =>
    hs (by simpa [hcomap] using hc)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective I.primeCompl z
    rw [Localization.localRingHom_mk'] at hz
    rw [IsLocalization.mk'_eq_zero_iff] at hz ⊢
    obtain ⟨⟨m, hm⟩, hmeq⟩ := hz
    obtain ⟨s, rfl⟩ := hf m
    obtain ⟨w, hw, hweq⟩ := hker (s * a) (by simpa using hmeq)
    exact ⟨⟨w * s, I.primeCompl.mul_mem hw (hpre s hm)⟩, (mul_assoc w s a).trans hweq⟩
  · intro z
    obtain ⟨⟨b, t'⟩, rfl⟩ := IsLocalization.mk'_surjective J.primeCompl z
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨t, ht⟩ := hf t'.val
    refine ⟨IsLocalization.mk' (Localization.AtPrime I) a ⟨t, hpre t (ht ▸ t'.property)⟩, ?_⟩
    simp [ht]

/-- Supporting lemma: a localization of the product at a prime is ring-isomorphic to a
localization of one of the factors at a prime. -/

private theorem isNormalRing_pi.exists_factor_localization
    {ι : Type*} [Finite ι] (R : ι → Type*) [∀ i, CommRing (R i)]
    (p : Ideal (∀ i, R i)) [p.IsPrime] :
    ∃ (i₀ : ι) (q : Ideal (R i₀)) (_ : q.IsPrime),
      Nonempty (Localization.AtPrime p ≃+* Localization.AtPrime q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hsum : (1 : ∀ i, R i) = ∑ i, Pi.single i 1 := by
    ext j
    simp [Finset.sum_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, Pi.single i₀ (1 : R i₀) ∉ p := by
    by_contra! hcon
    exact ‹p.IsPrime›.ne_top
      ((Ideal.eq_top_iff_one _).2 (hsum ▸ Ideal.sum_mem _ fun i _ => hcon i))
  set f : (∀ i, R i) →+* R i₀ := Pi.evalRingHom R i₀ with hf_def
  have hfsurj : Function.Surjective f := Function.surjective_eval i₀
  have hker : ∀ k, f k = 0 → ∃ w ∉ p, w * k = 0 := by
    intro k hk
    refine ⟨Pi.single i₀ (1 : R i₀), hi₀, ?_⟩
    ext j
    by_cases hj : j = i₀
    · subst hj
      simpa [hf_def] using hk
    · simp [hj]
  have hkerle : RingHom.ker f ≤ p := fun x hx => by
    obtain ⟨w, hw, h0⟩ := hker x (RingHom.mem_ker.mp hx)
    exact (‹p.IsPrime›.mem_or_mem (h0 ▸ p.zero_mem : w * x ∈ p)).resolve_left hw
  have hJprime : (Ideal.map f p).IsPrime := Ideal.map_isPrime_of_surjective hfsurj hkerle
  have hcomap : p = Ideal.comap f (Ideal.map f p) := by
    rw [Ideal.comap_map_of_surjective f hfsurj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hkerle]
  exact ⟨i₀, _, hJprime, ⟨RingEquiv.ofBijective _
    (isNormalRing_pi.localRingHom_bijective f hfsurj _ p hcomap hker)⟩⟩

/-- A finite product of normal rings is normal.
(Stacks Lemma 10.37.16, tag `0CYA`.) -/

theorem isNormalRing_pi
    {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (h : ∀ i, IsNormalRing (R i)) :
    IsNormalRing (∀ i, R i) := by
  refine isNormalRing_iff.2 fun p hp => ?_
  obtain ⟨i₀, q, hq, ⟨e⟩⟩ := isNormalRing_pi.exists_factor_localization R p
  obtain ⟨_, _⟩ := isNormalRing_iff.1 (h i₀) q
  have hdom : IsDomain (Localization.AtPrime p) := e.injective.isDomain e.toRingHom
  exact ⟨hdom, IsIntegrallyClosed.of_equiv e.symm⟩

#print axioms isNormalRing_pi
