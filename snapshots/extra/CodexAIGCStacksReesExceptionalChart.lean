import CodexAIGCStacksReesUnitChart

/-
SPDX-License-Identifier: Apache-2.0
https://github.com/AxiomMath/Stacks/blob/c496df0d9beea9deaeabcea8492605f9a0a2313b/StacksFrontier/AlgebraicGeometry/Blowup/AffineChart.lean
SHA-256 1adbb95d7a4db93c0eb89d9c852e4f804efcf4c4d7b11694e32948e5fe83c688
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization Polynomial

universe u

namespace CodexAIGC.Stacks.Blowup

variable {R : Type u} [CommRing R] (I : Ideal R) (a : R)

/-- The evaluation `R[It] → R_a` of the Rees algebra at `1/a`: it sends the degree-`n` monomial
`monomial n r` to the fraction `r / aⁿ`. -/
def reesToAway : reesAlgebra I →ₐ[R] Localization.Away a :=
  (Polynomial.aeval (IsLocalization.Away.invSelf a)).comp (reesAlgebra I).val

/-- The fraction `r / aⁿ` of `R_a` written through `1/a`. -/
theorem mk_eq_algebraMap_mul_invSelf_pow (n : ℕ) (r : R) :
    (Localization.mk r ⟨a ^ n, n, rfl⟩ : Localization.Away a)
      = algebraMap R (Localization.Away a) r * IsLocalization.Away.invSelf a ^ n := by
  rw [IsLocalization.Away.invSelf, ← Localization.mk_eq_mk', ← Localization.mk_one_eq_algebraMap,
    Localization.mk_pow, Localization.mk_mul]
  congr 1
  · ring
  · exact Subtype.ext (by simp)

/-- The evaluation sends the degree-`n` part of the Rees algebra to the fractions `r / aⁿ`. -/
theorem reesToAway_reesMonomial (n : ℕ) (r : (I ^ n : Ideal R)) :
    reesToAway I a (reesMonomial I n r)
      = (Localization.mk (r : R) ⟨a ^ n, n, rfl⟩ : Localization.Away a) := by
  rw [mk_eq_algebraMap_mul_invSelf_pow]
  simp [reesToAway, Polynomial.aeval_monomial]

/-- The evaluation sends `a⁽¹⁾` to `1`. -/
theorem reesToAway_reesDegOne (ha : a ∈ I) : reesToAway I a (reesDegOne I ha) = 1 := by
  simp [reesToAway, coe_reesDegOne, Polynomial.aeval_monomial, IsLocalization.Away.mul_invSelf]

/-- The image of `a⁽¹⁾` under the evaluation is a unit, so the evaluation factors through the
localization of the Rees algebra at `a⁽¹⁾`. -/
theorem isUnit_reesToAway_reesDegOne (ha : a ∈ I) :
    IsUnit ((reesToAway I a).toRingHom (reesDegOne I ha)) := by
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, reesToAway_reesDegOne]
  exact isUnit_one

/-- The chart map `(R[It])_{(a⁽¹⁾)} → R_a`: the degree-zero part of the localization of the Rees
algebra at `a⁽¹⁾` sits inside that localization, which maps to `R_a` by the evaluation at `1/a`.
It is injective with image the affine blowup algebra `R[I/a]`; see
`Stacks.Blowup.reesAwayEquivAffineBlowup`. -/
def reesAwayToAway (ha : a ∈ I) :
    Away (reesGrading I) (reesDegOne I ha) →+* Localization.Away a :=
  (IsLocalization.Away.lift (S := Localization.Away (reesDegOne I ha))
      (reesDegOne I ha) (isUnit_reesToAway_reesDegOne I a ha)).comp
    (algebraMap (Away (reesGrading I) (reesDegOne I ha))
      (Localization (Submonoid.powers (reesDegOne I ha))))

/-- The chart map on a fraction with homogeneous numerator: since `a⁽¹⁾` is sent to `1`, the
denominator disappears. -/
theorem reesAwayToAway_mk (ha : a ∈ I) (n : ℕ) (x : reesAlgebra I)
    (hx : x ∈ reesGrading I (n • 1)) :
    reesAwayToAway I a ha (Away.mk (reesGrading I) (reesDegOne_mem_reesGrading I ha) n x hx)
      = reesToAway I a x := by
  rw [reesAwayToAway, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, Localization.mk_eq_mk', IsLocalization.Away.lift,
    IsLocalization.lift_mk'_spec]
  simp [map_pow, reesToAway_reesDegOne]

/-- The fraction `r / aⁿ`, for `r ∈ Iⁿ`, as an element of the chart `(R[It])_{(a⁽¹⁾)}`. -/
def reesAwayMk (ha : a ∈ I) (n : ℕ) (r : (I ^ n : Ideal R)) :
    Away (reesGrading I) (reesDegOne I ha) :=
  Away.mk (reesGrading I) (reesDegOne_mem_reesGrading I ha) n (reesMonomial I n r)
    (by rw [smul_eq_mul, mul_one]; exact (reesMonomial I n r).2)

/-- The chart map sends `r / aⁿ` to `r / aⁿ`. -/
theorem reesAwayToAway_reesAwayMk (ha : a ∈ I) (n : ℕ) (r : (I ^ n : Ideal R)) :
    reesAwayToAway I a ha (reesAwayMk I a ha n r)
      = (Localization.mk (r : R) ⟨a ^ n, n, rfl⟩ : Localization.Away a) := by
  rw [reesAwayMk, reesAwayToAway_mk, reesToAway_reesMonomial]

/-- Every element of the chart `(R[It])_{(a⁽¹⁾)}` is a fraction `r / aⁿ` with `r ∈ Iⁿ`. -/
theorem reesAwayMk_surjective (ha : a ∈ I) (z : Away (reesGrading I) (reesDegOne I ha)) :
    ∃ (n : ℕ) (r : (I ^ n : Ideal R)), reesAwayMk I a ha n r = z := by
  obtain ⟨n, x, hx, rfl⟩ := Away.mk_surjective (reesGrading I) (reesDegOne_mem_reesGrading I ha) z
  have hx' : x ∈ reesGrading I n := by simpa using hx
  refine ⟨n, ⟨(x : R[X]).coeff n, x.2 n⟩, ?_⟩
  apply HomogeneousLocalization.val_injective
  rw [reesAwayMk, Away.val_mk, Away.val_mk]
  congr 1
  exact Subtype.ext (coe_eq_monomial I hx').symm

/-- Multiplying a homogeneous element by a power of `a⁽¹⁾` multiplies its coefficient by the
corresponding power of `a` and shifts its degree. -/
theorem coe_reesDegOne_pow_mul (ha : a ∈ I) (k j : ℕ) (x : reesAlgebra I) (p : R)
    (hp : (x : R[X]) = monomial j p) :
    ((reesDegOne I ha ^ k * x : reesAlgebra I) : R[X]) = monomial (k + j) (a ^ k * p) := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_reesDegOne, hp, Polynomial.monomial_pow,
    Polynomial.monomial_mul_monomial, one_mul]

/-- Two fractions `r / aⁿ` and `s / aᵐ` agree in the chart `(R[It])_{(a⁽¹⁾)}` exactly when
`aᵏ (aᵐ r - aⁿ s) = 0` in `R` for some `k`, which is the equality criterion of the affine blowup
algebra recorded in `affineBlowup_repr_eq_iff`. -/
theorem reesAwayMk_eq_iff (ha : a ∈ I) {n m : ℕ} (r : (I ^ n : Ideal R)) (s : (I ^ m : Ideal R)) :
    reesAwayMk I a ha n r = reesAwayMk I a ha m s ↔
      ∃ k : ℕ, a ^ k * (a ^ m * r - a ^ n * s) = 0 := by
  have h : ∀ (k i j : ℕ) (t : (I ^ j : Ideal R)),
      ((reesDegOne I ha ^ k * (reesDegOne I ha ^ i * reesMonomial I j t) : reesAlgebra I) : R[X])
        = monomial (k + (i + j)) (a ^ k * (a ^ i * t)) := fun k i j t =>
    coe_reesDegOne_pow_mul I a ha k (i + j) _ _
      (coe_reesDegOne_pow_mul I a ha i j _ _ (coe_reesMonomial I t))
  have key : ∀ k : ℕ, reesDegOne I ha ^ k * (reesDegOne I ha ^ m * reesMonomial I n r)
        = reesDegOne I ha ^ k * (reesDegOne I ha ^ n * reesMonomial I m s) ↔
      a ^ k * (a ^ m * r - a ^ n * s) = 0 := fun k => by
    rw [Subtype.ext_iff, h, h, add_comm n m, (Polynomial.monomial_injective _).eq_iff, mul_sub,
      sub_eq_zero]
  rw [HomogeneousLocalization.ext_iff_val, reesAwayMk, reesAwayMk, Away.val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hc⟩
    exact ⟨k, (key k).mp hc⟩
  · rintro ⟨k, hk⟩
    exact ⟨⟨_, k, rfl⟩, (key k).mpr hk⟩

/-- Evaluation embeds the actual degree-zero standard chart into (R_a). -/
theorem reesAwayToAway_injective (ha : a ∈ I) :
    Function.Injective (reesAwayToAway I a ha) := by
  intro z w h
  obtain ⟨n, r, rfl⟩ := reesAwayMk_surjective I a ha z
  obtain ⟨m, s, rfl⟩ := reesAwayMk_surjective I a ha w
  rw [reesAwayToAway_reesAwayMk, reesAwayToAway_reesAwayMk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h
  apply (reesAwayMk_eq_iff I a ha r s).mpr
  refine ⟨k, ?_⟩
  simpa only [mul_sub, sub_eq_zero, mul_comm] using hk

/-- The ring map of the standard chart over the affine base. -/
def exceptionalChartBase (ha : a ∈ I) : R →+* Away (reesGrading I) (reesDegOne I ha) :=
  (fromZeroRingHom (reesGrading I) (Submonoid.powers (reesDegOne I ha))).comp
    (reesGradingZeroEquiv I).toRingHom

theorem exceptionalChartBase_eval (ha : a ∈ I) (r : R) :
    reesAwayToAway I a ha (exceptionalChartBase I a ha r) =
      algebraMap R (Localization.Away a) r := by
  rw [exceptionalChartBase, reesAwayToAway, RingHom.comp_apply, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_fromZeroRingHom,
    Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  change Polynomial.aeval (IsLocalization.Away.invSelf a)
    (((algebraMap R (reesGrading I 0) r : reesGrading I 0) : reesAlgebra I) : R[X]) = _
  rw [SetLike.GradeZero.coe_algebraMap]
  simp

/-- The chart generator of the inverse image of the centre is regular. -/
theorem exceptionalChartBase_mem_nonZeroDivisors (ha : a ∈ I) :
    exceptionalChartBase I a ha a ∈ nonZeroDivisors (Away (reesGrading I) (reesDegOne I ha)) := by
  have right_regular (w : Away (reesGrading I) (reesDegOne I ha))
      (hw : w * exceptionalChartBase I a ha a = 0) : w = 0 := by
    apply reesAwayToAway_injective I a ha
    have hw' := congrArg (reesAwayToAway I a ha) hw
    rw [map_mul, exceptionalChartBase_eval, map_zero] at hw'
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a
    rw [← hu] at hw'
    simpa using (Units.mul_left_eq_zero u).mp hw'
  refine mem_nonZeroDivisors_iff.mpr ⟨?_, right_regular⟩
  intro w hw
  exact right_regular w ((mul_comm w (exceptionalChartBase I a ha a)).trans hw)

/-- On the actual standard chart the pulled-back centre ideal is generated by the
image of the section used to define the chart. -/
theorem exceptionalChartBase_idealMap_eq_span (ha : a ∈ I) :
    Ideal.map (exceptionalChartBase I a ha) I =
      Ideal.span {exceptionalChartBase I a ha a} := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    refine ⟨reesAwayMk I a ha 1 ⟨y, by simpa using hy⟩, ?_⟩
    apply reesAwayToAway_injective I a ha
    rw [map_mul, exceptionalChartBase_eval, exceptionalChartBase_eval, reesAwayToAway_reesAwayMk]
    rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    exact Ideal.mem_map_of_mem _ ha

end CodexAIGC.Stacks.Blowup

#print axioms CodexAIGC.Stacks.Blowup.reesAwayMk_eq_iff
#print axioms CodexAIGC.Stacks.Blowup.reesAwayToAway_injective
#print axioms CodexAIGC.Stacks.Blowup.exceptionalChartBase_eval
#print axioms CodexAIGC.Stacks.Blowup.exceptionalChartBase_mem_nonZeroDivisors
#print axioms CodexAIGC.Stacks.Blowup.exceptionalChartBase_idealMap_eq_span
