import CodexAIGCStacksNormalRingProductDecomposition431
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree

/-!
Fixed-c496 closed etale-over-normal-domain proof cut at the original Mathlib fab/Lean431.
The actual D, S, FractionRing D and tensor-product carriers remain unchanged.
This supplies the domain-base lemma; it does not assert the full smooth-normal,
geometric-normal TFAE, 055W,057J,057K,057L or Chapter4 conclusion.
Source only; independent mathematical review and native acceptance remain pending.
-/

open scoped TensorProduct

universe u v w

theorem TensorProduct.exists_algebraMap_eq_toIntegralClosure {D Q S : Type*} [CommRing D]
    [CommRing Q] [Algebra D Q] [CommRing S] [Algebra D S] (h : integralClosure D Q = ⊥)
    (z : S ⊗[D] (integralClosure D Q)) :
    ∃ y : S,
      algebraMap S (S ⊗[D] Q) y = (TensorProduct.toIntegralClosure D S Q z : S ⊗[D] Q) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp [TensorProduct.toIntegralClosure]⟩
  | tmul s c =>
      obtain ⟨d, hd⟩ : ∃ d : D, algebraMap D Q d = (c : Q) := by
        have hc : (c : Q) ∈ (⊥ : Subalgebra D Q) := h ▸ c.2
        simpa [Algebra.mem_bot] using hc
      refine ⟨d • s, ?_⟩
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
      simp [TensorProduct.toIntegralClosure, ← hd, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul']
  | add z w hz hw =>
      obtain ⟨y, hy⟩ := hz
      obtain ⟨y', hy'⟩ := hw
      exact ⟨y + y', by rw [map_add, hy, hy', map_add, Subalgebra.coe_add]⟩

/-- A ring with finitely many minimal primes, whose total ring of fractions is a base change
`S ⊗[D] Frac D`: the minimal primes of `S` avoid the nonzerodivisors, so they are among the
primes of the total ring of fractions, of which there are finitely many when it is Artinian. -/
private theorem finite_minimalPrimes_of_isArtinianRing {D S : Type*} [CommRing D] [IsDomain D]
    [CommRing S] [IsReduced S] [Algebra D S] [IsArtinianRing (S ⊗[D] FractionRing D)]
    [IsFractionRing S (S ⊗[D] FractionRing D)] : (minimalPrimes S).Finite := by
  have hdisj : ∀ p ∈ minimalPrimes S,
      Disjoint (nonZeroDivisors S : Set S) (p : Set S) := by
    intro p hp
    rw [Set.disjoint_right]
    intro x hx hx'
    obtain ⟨y, hy0, hxy⟩ :=
      mem_zeroDivisorSet.mp (mem_minimalPrime_imp_zeroDivisor S p hp x hx)
    exact hy0 (mem_nonZeroDivisors_iff_right.mp hx' y (by rw [mul_comm]; exact hxy))
  have : Finite (minimalPrimes S) := by
    refine Finite.of_injective (fun p : minimalPrimes S ↦ (⟨_, ((IsLocalization.orderIsoOfPrime
      (nonZeroDivisors S) (S ⊗[D] FractionRing D)).symm ⟨p.1, p.2.1.1, hdisj p.1 p.2⟩).2⟩ :
        PrimeSpectrum (S ⊗[D] FractionRing D))) fun p q hpq ↦ ?_
    have h := (IsLocalization.orderIsoOfPrime (nonZeroDivisors S)
      (S ⊗[D] FractionRing D)).symm.injective (Subtype.ext (congrArg PrimeSpectrum.asIdeal hpq))
    rw [Subtype.mk.injEq] at h
    exact Subtype.ext h
  exact Set.toFinite _

/-- **An étale algebra over a normal domain is a normal ring.** It is reduced, embedding into the
étale, hence reduced, algebra `S ⊗[D] Frac D` over the field `Frac D`; that algebra is finite over
`Frac D`, hence Artinian, so it is the total ring of fractions of `S` and `S` has finitely many
minimal primes; and `S` is integrally closed in it, since integral closure commutes with smooth
base change (`TensorProduct.toIntegralClosure_bijective_of_smooth`). Lemma 030C turns those three
facts into normality. -/
theorem IsNormalRing.of_etale_of_isDomain (D S : Type*) [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [CommRing S] [Algebra D S] [Algebra.Etale D S] : IsNormalRing S := by
  have hredA : IsReduced (FractionRing D ⊗[D] S) :=
    Algebra.FormallyUnramified.isReduced_of_field (FractionRing D) _
  have : Module.Finite (FractionRing D) (FractionRing D ⊗[D] S) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing D) _
  have : IsArtinianRing (FractionRing D ⊗[D] S) := IsArtinianRing.of_finite (FractionRing D) _
  let e : (S ⊗[D] FractionRing D) ≃+* (FractionRing D ⊗[D] S) :=
    (Algebra.TensorProduct.comm D S (FractionRing D)).toRingEquiv
  have : IsArtinianRing (S ⊗[D] FractionRing D) := e.symm.isArtinianRing
  have hM : Algebra.algebraMapSubmonoid S (nonZeroDivisors D) ≤ nonZeroDivisors S := by
    rintro _ ⟨d, hd, rfl⟩
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    rw [mul_comm, ← Algebra.smul_def] at hy
    exact (smul_eq_zero.mp hy).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have hinj : Function.Injective (algebraMap S (S ⊗[D] FractionRing D)) :=
    IsLocalization.injective _ hM
  have : IsReduced S :=
    isReduced_of_injective (e.toRingHom.comp (algebraMap S (S ⊗[D] FractionRing D)))
      fun a b h ↦ hinj (e.injective h)
  have : IsFractionRing S (S ⊗[D] FractionRing D) := by
    refine IsLocalization.of_le _ _ hM fun r hr ↦ ?_
    have h1 := IsLocalization.map_nonZeroDivisors_le
      (Algebra.algebraMapSubmonoid S (nonZeroDivisors D))
      (S := S ⊗[D] FractionRing D) (Submonoid.mem_map_of_mem _ hr)
    exact IsArtinianRing.isUnit_of_mem_nonZeroDivisors h1
  have hbot : integralClosure D (FractionRing D) = ⊥ :=
    IsIntegrallyClosed.integralClosure_eq_bot D (FractionRing D)
  have hIC : IsIntegrallyClosed S := by
    rw [isIntegrallyClosed_iff_isIntegrallyClosedIn (S ⊗[D] FractionRing D)]
    refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {x} hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
      (R := D) (S := S) (B := FractionRing D)).2 ⟨x, hx⟩
    obtain ⟨y, hy⟩ := TensorProduct.exists_algebraMap_eq_toIntegralClosure hbot z
    exact ⟨y, hy.trans (congrArg Subtype.val hz)⟩
  exact ((isIntegrallyClosed_tfae_of_finite_minimalPrimes
    (finite_minimalPrimes_of_isArtinianRing (D := D))).out 0 1).mpr hIC

#print axioms TensorProduct.exists_algebraMap_eq_toIntegralClosure
#print axioms IsNormalRing.of_etale_of_isDomain
