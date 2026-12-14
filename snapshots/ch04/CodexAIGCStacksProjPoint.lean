import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Tactic.LinearCombination

/- SPDX-License-Identifier: Apache-2.0
Selected projective point lemmas from AxiomMath/Stacks.
Commit: c496df0d9beea9deaeabcea8492605f9a0a2313b
Source: StacksFrontier/AlgebraicGeometry/Constructions/ProjPointOfRingHom.lean
Git blob: c74cd06d49c16a9cba9abd2b88b716db99e1fe8b
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

namespace CodexAIGC.StacksProjPoint

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {B : Type u} [CommRing B]

/-- The inverse of the `n`-th power of a unit is characterized by its product with that power. -/
theorem eq_val_inv_pow_of_mul_eq_one {C : Type u} [CommRing C] (v : Cˣ) (n : ℕ) {y : C}
    (h : y * (v : C) ^ n = 1) : y = ↑(v⁻¹ ^ n) := by
  rw [← Units.val_pow_eq_pow_val, mul_comm] at h
  rw [inv_pow]
  exact Units.eq_inv_of_mul_eq_one_left h

/-- The inverse of the `n`-th power of a unit, times that power, is one. -/
theorem val_inv_pow_mul_pow {C : Type u} [CommRing C] {x : C} (hx : IsUnit x) (n : ℕ) :
    (↑(hx.unit⁻¹ ^ n) : C) * x ^ n = 1 := by
  rw [show x ^ n = ↑(hx.unit ^ n) by simp, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]

/-- The ring homomorphism `A_{(t)} → B` induced by a ring homomorphism `φ : A →+* B` sending `t`
to a unit. -/
def awayEval (φ : A →+* B) (t : A) (hu : IsUnit (φ t)) : Away 𝒜 t →+* B :=
  (IsLocalization.Away.lift t hu).comp (algebraMap (Away 𝒜 t) (Localization.Away t))

/-- The value of `awayEval` on a fraction `a / tⁿ`. -/
theorem awayEval_mk (φ : A →+* B) {t : A} (hu : IsUnit (φ t)) {d : ℕ} (htd : t ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    awayEval 𝒜 φ t hu (Away.mk 𝒜 htd n a ha) = φ a * ↑(hu.unit⁻¹ ^ n) := by
  simp only [awayEval, RingHom.coe_comp, Function.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk, Localization.mk_eq_mk']
  rw [IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  change φ a = φ (t ^ n) * (φ a * ↑(hu.unit⁻¹ ^ n))
  rw [map_pow, mul_left_comm, mul_comm (φ t ^ n), val_inv_pow_mul_pow, mul_one]

/-- The `B`-valued point of `Proj A` determined by `φ : A →+* B`, read on the chart `D₊(t)`. -/
def point (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) :
    Spec (.of B) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (awayEval 𝒜 φ t hu)) ≫ Proj.awayι 𝒜 t htd hd

/-- The point does not depend on how the chart element is written. -/
theorem point_congr (φ : A →+* B) {t t' : A} (h : t = t') {d : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d) (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t' htd' hd hu' := by
  subst h
  rfl

/-- Equal ring homomorphisms give equal points. -/
theorem point_congr_ringHom {φ φ' : A →+* B} (h : φ = φ') (t : A) {d : ℕ} (htd : t ∈ 𝒜 d)
    (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ' t)) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ' t htd hd hu' := by
  subst h
  rfl

/-- The point does not depend on the degree in which the chart element is recorded. -/
theorem point_congr_deg (φ : A →+* B) {t : A} {d d' : ℕ} (h : d = d') (htd : t ∈ 𝒜 d)
    (htd' : t ∈ 𝒜 d') (hd : 0 < d) (hd' : 0 < d') (hu : IsUnit (φ t)) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t htd' hd' hu := by
  subst h
  rfl

/-- Passing from the chart `D₊(t)` to the smaller chart `D₊(t t')` is compatible with the maps
induced by `φ`. -/
theorem awayEval_comp_awayMap (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d') (hu : IsUnit (φ t)) (hux : IsUnit (φ (t * t'))) :
    (awayEval 𝒜 φ (t * t') hux).comp (awayMap 𝒜 htd' (x := t * t') rfl) =
      awayEval 𝒜 φ t hu := by
  ext x
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 htd x
  rw [RingHom.comp_apply, awayMap_mk, awayEval_mk, awayEval_mk, map_mul, map_pow, mul_assoc]
  congr 1
  refine eq_val_inv_pow_of_mul_eq_one hu.unit n ?_
  have h1 : (↑(hux.unit⁻¹ ^ n) : B) * (φ t ^ n * φ t' ^ n) = 1 := by
    rw [← mul_pow, ← map_mul]
    exact val_inv_pow_mul_pow hux n
  rw [IsUnit.unit_spec]
  linear_combination h1

/-- The point read on `D₊(t)` is the point read on `D₊(t t')`. -/
theorem point_eq_point_mul (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d)
    (htd' : t' ∈ 𝒜 d') (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu =
      point 𝒜 φ (t * t') (SetLike.mul_mem_graded htd htd') (hd.trans_le (d.le_add_right d'))
        (by rw [map_mul]; exact hu.mul hu') := by
  have hux : IsUnit (φ (t * t')) := by simpa only [map_mul] using hu.mul hu'
  unfold point
  rw [← awayEval_comp_awayMap 𝒜 φ htd htd' hu hux, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc, Proj.SpecMap_awayMap_awayι]

/-- **The point does not depend on the chart.** -/
theorem point_indep (φ : A →+* B) {t t' : A} {d d' : ℕ} (htd : t ∈ 𝒜 d) (htd' : t' ∈ 𝒜 d')
    (hd : 0 < d) (hd' : 0 < d') (hu : IsUnit (φ t)) (hu' : IsUnit (φ t')) :
    point 𝒜 φ t htd hd hu = point 𝒜 φ t' htd' hd' hu' := by
  rw [point_eq_point_mul 𝒜 φ htd htd' hd hu hu', point_eq_point_mul 𝒜 φ htd' htd hd' hu' hu]
  have hux : IsUnit (φ (t * t')) := by simpa only [map_mul] using hu.mul hu'
  rw [point_congr 𝒜 φ (mul_comm t t') _
    (by rw [mul_comm]; exact SetLike.mul_mem_graded htd htd') _ hux
    (by rw [mul_comm]; exact hux)]
  exact point_congr_deg 𝒜 φ (add_comm d d') _ _ _ _ _

/-- `awayEval` on the degree-zero elements is `φ`. -/
theorem awayEval_fromZeroRingHom (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d)
    (hu : IsUnit (φ t)) (a : 𝒜 0) :
    awayEval 𝒜 φ t hu (fromZeroRingHom 𝒜 (Submonoid.powers t) a) = φ (a : A) := by
  have : fromZeroRingHom 𝒜 (Submonoid.powers t) a =
      Away.mk 𝒜 htd 0 (a : A) (by simp) := by
    ext
    change (HomogeneousLocalization.mk ⟨0, a, 1, one_mem _⟩).val = _
    rw [HomogeneousLocalization.val_mk, Away.val_mk]
    congr 1
    ext
    simp
  rw [this, awayEval_mk, pow_zero, Units.val_one, mul_one]

/-- The composite of a point with the morphism `Proj A ⟶ Spec A₀` is `φ` restricted to `A₀`. -/
theorem point_comp_toSpecZero (φ : A →+* B) (t : A) {d : ℕ} (htd : t ∈ 𝒜 d) (hd : 0 < d)
    (hu : IsUnit (φ t)) :
    point 𝒜 φ t htd hd hu ≫ Proj.toSpecZero 𝒜 =
      Spec.map (CommRingCat.ofHom (φ.comp (algebraMap (𝒜 0) A))) := by
  have key : (awayEval 𝒜 φ t hu).comp (fromZeroRingHom 𝒜 (Submonoid.powers t)) =
      φ.comp (algebraMap (𝒜 0) A) := by
    ext a
    rw [RingHom.comp_apply, awayEval_fromZeroRingHom 𝒜 φ t htd hu]
    rfl
  unfold point
  rw [Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp, ← CommRingCat.ofHom_comp, key]

/-- Two points read on the same chart agree only if the induced maps on the degree-zero
localization agree. -/
theorem awayEval_eq_of_point_eq {φ φ' : A →+* B} {t : A} {d : ℕ} (htd : t ∈ 𝒜 d)
    (hd : 0 < d) (hu : IsUnit (φ t)) (hu' : IsUnit (φ' t))
    (h : point 𝒜 φ t htd hd hu = point 𝒜 φ' t htd hd hu') :
    awayEval 𝒜 φ t hu = awayEval 𝒜 φ' t hu' := by
  unfold point at h
  rw [cancel_mono] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

end CodexAIGC.StacksProjPoint
