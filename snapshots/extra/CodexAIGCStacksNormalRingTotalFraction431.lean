import CodexAIGCStacksNormalRingCore431
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.LinearCombination

/-!
SPDX-License-Identifier: Apache-2.0

The complete local-to-global total-fraction-ring part of fixed-c496 normal
ring Defs, including Stacks034M. The original four mathematical statements
and all four proof bodies are retained. Normality is the actual all-prime
localization condition imported from NormalRingCore431; it is not replaced
by the stronger condition of being a global domain.

The first proof clears an integral element's denominator outside the same
original prime. The second applies actual submodule localization at maximal
ideals to the original FractionRing R. The remaining two prove integral
closedness without adding an IsDomain R premise. Noetherian, regularity,
Serre, finite-minimal-prime and desired-result premises are not introduced.

Only the Stacks/EGA tag annotation is omitted. All required localization,
module and integral-closure APIs are the fixed native431 ones.
This is source-only work: independent source/API review, the source closure
and actual Lean/native/axiom checking remain pending. It is a genuine input
to the subsequent030C product-of-domains argument, not a complete057J/057K.
-/

noncomputable section
set_option autoImplicit false

/-- If `R_P` is integrally closed, every integral element of the total ring of fractions of `R`
has a denominator outside `P` that puts it in the image of `R`. -/
theorem exists_mem_primeCompl_mul_eq_algebraMap
    (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime]
    [IsIntegrallyClosed (Localization.AtPrime P)]
    (x : FractionRing R) (hx : IsIntegral R x) :
    ∃ t ∈ P.primeCompl, ∃ r : R, algebraMap R (FractionRing R) t * x
        = algebraMap R (FractionRing R) r := by
  let K := FractionRing R
  let Rp := Localization.AtPrime P
  let Kp := FractionRing Rp
  have hf (y : nonZeroDivisors R) : IsUnit ((algebraMap Rp Kp).comp (algebraMap R Rp) y) :=
    IsLocalization.map_units Kp (⟨_, Submonoid.mem_comap.mp
      (IsLocalization.nonZeroDivisors_le_comap P.primeCompl Rp y.2)⟩ : nonZeroDivisors Rp)
  let g : K →+* Kp := IsLocalization.lift hf
  have hg (a : R) : g (algebraMap R K a) = algebraMap Rp Kp (algebraMap R Rp a) :=
    IsLocalization.lift_eq hf a
  obtain ⟨ρ, hρ⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.map_of_comp_eq (algebraMap R Rp) g (IsLocalization.lift_comp hf).symm)
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj P.primeCompl ρ
  have hz : g (algebraMap R K s * x - algebraMap R K a) = 0 := by
    have h := congrArg (algebraMap Rp Kp) has
    rw [map_mul] at h
    rw [map_sub, map_mul, hg, hg, ← hρ]
    linear_combination h
  obtain ⟨⟨b, d⟩, hbd⟩ := IsLocalization.surj (nonZeroDivisors R)
    (algebraMap R K s * x - algebraMap R K a)
  have hb : algebraMap R Rp b = 0 := by
    rw [← IsFractionRing.to_map_eq_zero_iff (K := Kp), ← hg, ← hbd, map_mul, hz, zero_mul]
  obtain ⟨w, hw⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl Rp b).mp hb
  refine ⟨w * s, P.primeCompl.mul_mem w.2 s.2, w * a, ?_⟩
  have hwz : algebraMap R K w * (algebraMap R K s * x - algebraMap R K a) = 0 := by
    rw [← (IsLocalization.map_units K d).mul_left_eq_zero, mul_assoc, hbd, ← map_mul, hw,
      map_zero]
  rw [map_mul, map_mul]
  linear_combination hwz

/-- If all maximal localizations of `R` are integrally closed, every integral element of its
total ring of fractions lies in the image of `R`. -/
theorem exists_algebraMap_eq_of_isIntegral_of_forall_localization_maximal
    (R : Type*) [CommRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal], IsIntegrallyClosed (Localization.AtPrime P))
    (x : FractionRing R) (hx : IsIntegral R x) :
    ∃ r : R, algebraMap R (FractionRing R) r = x := by
  refine Submodule.mem_one.mp <| Submodule.mem_of_localization_maximal
    (fun P _ => LocalizedModule P.primeCompl (FractionRing R))
    (fun P _ => LocalizedModule.mkLinearMap P.primeCompl (FractionRing R)) x 1 fun P _ => ?_
  have := h P
  obtain ⟨t, htP, r, heq⟩ := exists_mem_primeCompl_mul_eq_algebraMap R P x hx
  rw [Submodule.mem_localized₀]
  refine ⟨algebraMap R (FractionRing R) r, Submodule.algebraMap_mem r, ⟨t, htP⟩, ?_⟩
  rw [← IsLocalizedModule.mk_eq_mk', LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq]
  refine ⟨1, ?_⟩
  simp only [one_smul, Submonoid.mk_smul]
  rw [Algebra.smul_def, ← heq]

/-- A commutative ring whose localizations at all maximal ideals are integrally closed is
integrally closed in its total ring of fractions; no domain hypothesis is needed. -/
theorem IsIntegrallyClosed.of_forall_localization_maximal {R : Type*} [CommRing R]
    (h : ∀ (P : Ideal R) [P.IsMaximal], IsIntegrallyClosed (Localization.AtPrime P)) :
    IsIntegrallyClosed R := by
  refine ⟨IsFractionRing.injective R (FractionRing R), fun {x} =>
    ⟨exists_algebraMap_eq_of_isIntegral_of_forall_localization_maximal R h x, ?_⟩⟩
  rintro ⟨y, rfl⟩
  exact isIntegral_algebraMap

/-- A normal ring `R` is integrally closed in its total ring of fractions
`Q(R) = FractionRing R`. -/
theorem IsNormalRing.isIntegrallyClosed
    {R : Type*} [CommRing R] (hR : IsNormalRing R) :
    IsIntegrallyClosed R :=
  IsIntegrallyClosed.of_forall_localization_maximal fun P _ => (isNormalRing_iff.mp hR P).2

#print axioms exists_mem_primeCompl_mul_eq_algebraMap
#print axioms exists_algebraMap_eq_of_isIntegral_of_forall_localization_maximal
#print axioms IsIntegrallyClosed.of_forall_localization_maximal
#print axioms IsNormalRing.isIntegrallyClosed
