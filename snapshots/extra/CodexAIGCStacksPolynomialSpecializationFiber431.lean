import CodexAIGCStacksRelativeDimensionResidueFiber431
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RingHom.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
SPDX-License-Identifier: Apache-2.0

Unfrozen source-only draft of the coefficient and fiber bridge in fixed-c496
Stacks 0520. A genuine finite polynomial map over a field is lifted through
an actual coefficient map A -> K. Uniform denominator clearing then proves
finiteness of the actual residue fiber at the original polynomial prime,
and hence a quasi-finite principal neighborhood without a target-finiteness
or quasi-finite hypothesis. The contraction equation and coefficient square
are explicit legitimate inputs, discharged later by the actual 051P change
of coordinates; that existence theorem is not assumed to have been proved.

Native431 lacks the newer mem_map_C_iff/ker_map names used in the primary.
The exact extended-coefficient-ideal formula is proved here from the actual
quotient coefficient map and finite monomial expansion. The complete 0520
existence and final source/target localization assembly remain pending.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open MvPolynomial
open scoped TensorProduct

namespace CodexAIGC.Stacks.PolynomialSpecializationFiber431

/-- Actual extension of a coefficient ideal, with no assumption on A. -/
theorem mem_extendedCoefficientIdeal_iff {σ A : Type*} [CommRing A]
    (I : Ideal A) (P : MvPolynomial σ A) :
    P ∈ I.map C ↔ ∀ m, P.coeff m ∈ I := by
  classical
  have hle : I.map (C : A →+* MvPolynomial σ A) ≤
      RingHom.ker (map (Ideal.Quotient.mk I) : MvPolynomial σ A →+* _) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change map (Ideal.Quotient.mk I) (C a) = 0
    rw [map_C, Ideal.Quotient.eq_zero_iff_mem.mpr ha, C_0]
  constructor
  · intro hP m
    have hz : map (Ideal.Quotient.mk I) P = 0 := hle hP
    have hc := congrArg (coeff m) hz
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [coeff_map, coeff_zero] using hc
  · intro hP
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : monomial m (P.coeff m) = C (P.coeff m) * monomial m (1 : A) := by
      rw [C_mul_monomial, mul_one]
    rw [hm']
    exact (I.map C).mul_mem_right _ (Ideal.mem_map_of_mem C (hP m))

theorem comap_coefficientMap_span_variables {σ A B : Type*} [CommRing A] [CommRing B]
    (ρ : A →+* B) (s : Set σ) :
    (Ideal.span (X '' s : Set (MvPolynomial σ B))).comap (map ρ) =
      Ideal.map C (RingHom.ker ρ) ⊔ Ideal.span (X '' s) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_comap, mem_ideal_span_X_image] at hx
    let y : MvPolynomial σ A :=
      ∑ m ∈ x.support.filter (fun m => ∀ i ∈ s, m i = 0), monomial m (x.coeff m)
    have hy : ∀ m, y.coeff m = if (∀ i ∈ s, m i = 0) then x.coeff m else 0 := by
      intro m
      simp only [y, coeff_sum, coeff_monomial]
      rw [Finset.sum_ite_eq']
      by_cases hm : m ∈ x.support
      · simp [Finset.mem_filter, hm]
      · rw [mem_support_iff, not_not] at hm
        simp [hm]
    rw [← add_sub_cancel y x]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_extendedCoefficientIdeal_iff]
      intro m
      rw [hy]
      split_ifs with h
      · rw [RingHom.mem_ker]
        by_contra hne
        obtain ⟨i, hi, hmi⟩ := hx m (by rwa [mem_support_iff, coeff_map])
        exact hmi (h i hi)
      · exact zero_mem _
    · rw [mem_ideal_span_X_image]
      intro m hm
      rw [mem_support_iff, coeff_sub, hy] at hm
      by_contra h
      push_neg at h
      rw [if_pos h, sub_self] at hm
      exact hm rfl
  · rw [sup_le_iff, Ideal.map_le_iff_le_comap]
    refine ⟨fun a ha => ?_, Ideal.span_le.mpr ?_⟩
    · simp [RingHom.mem_ker.mp ha]
    · rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, map_X]
      exact Ideal.subset_span ⟨i, hi, rfl⟩

/-- If every element of the field `K` becomes an image under `ρ : A → K` after multiplication by
the image of some `b` with `ρ b ≠ 0`, then one `b` serves for any finite set of elements. -/
theorem exists_mul_mem_range_finset {A K : Type*} [CommRing A] [Field K] (ρ : A →+* K)
    (hρ : ∀ c : K, ∃ b, ρ b ≠ 0 ∧ ρ b * c ∈ ρ.range) (s : Finset K) :
    ∃ b, ρ b ≠ 0 ∧ ∀ c ∈ s, ρ b * c ∈ ρ.range := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert c s _ ih =>
    obtain ⟨b, hb, h⟩ := ih
    obtain ⟨b', hb', ⟨a, ha⟩⟩ := hρ c
    refine ⟨b * b', by simp [hb, hb'], fun d hd => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨b * a, by rw [map_mul, map_mul, ha]; ring⟩
    · obtain ⟨a', ha'⟩ := h d hd
      exact ⟨a' * b', by rw [map_mul, map_mul, ha']; ring⟩

/-- If `u` times each coefficient of a polynomial over `B` lies in the range of `ρ : A → B`, then
`C u * P` is the image of a polynomial over `A`. -/
theorem exists_map_eq_C_mul {A B σ : Type*} [CommRing A] [CommRing B] (ρ : A →+* B) (u : B)
    (P : MvPolynomial σ B) (h : ∀ m, P.coeff m ≠ 0 → u * P.coeff m ∈ ρ.range) :
    ∃ Q : MvPolynomial σ A, map ρ Q = C u * P := by
  classical
  change C u * P ∈ Set.range (map ρ : MvPolynomial σ A →+* _)
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_C_mul]
  by_cases h0 : P.coeff m = 0
  · exact ⟨0, by simp [h0]⟩
  · exact h m h0

/-- Clearing denominators in polynomials: under the hypothesis of
`exists_mul_mem_range_finset`, finitely many polynomials over `K` all become images of
polynomials over `A` after multiplication by one constant `ρ b ≠ 0`. -/
theorem exists_C_mul_mem_range_map {A K σ : Type*} [CommRing A] [Field K] (ρ : A →+* K)
    (hρ : ∀ c : K, ∃ b, ρ b ≠ 0 ∧ ρ b * c ∈ ρ.range) (s : Finset (MvPolynomial σ K)) :
    ∃ b, ρ b ≠ 0 ∧ ∀ P ∈ s, ∃ Q : MvPolynomial σ A, map ρ Q = C (ρ b) * P := by
  classical
  obtain ⟨b, hb, h⟩ := exists_mul_mem_range_finset ρ hρ (s.biUnion MvPolynomial.coeffs)
  exact ⟨b, hb, fun P hP => exists_map_eq_C_mul ρ _ P fun m hm =>
    h _ (Finset.mem_biUnion.mpr ⟨P, hP, coeff_mem_coeffs m hm⟩)⟩

/-- Let `ρ : A → K` be a map to a field such that every element of `K` becomes an image after
multiplication by a nonzero image, let `A[σ] → A[τ]` be an `A`-algebra map lifting a finite
`K`-algebra map `φ : K[σ] → K[τ]`, and let `P` be a prime of `A[σ]` whose constants are exactly
`ker ρ`. Then the fibre `κ(P) ⊗_{A[σ]} A[τ]` is a finite `κ(P)`-module. -/
theorem module_finite_fiber {A K σ τ : Type*} [CommRing A] [Field K] (ρ : A →+* K)
    (hρ : ∀ c : K, ∃ b, ρ b ≠ 0 ∧ ρ b * c ∈ ρ.range)
    [Algebra (MvPolynomial σ A) (MvPolynomial τ A)]
    [IsScalarTower A (MvPolynomial σ A) (MvPolynomial τ A)]
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (hφ : φ.toRingHom.Finite)
    (hcomm : (map ρ).comp (algebraMap (MvPolynomial σ A) (MvPolynomial τ A)) =
      φ.toRingHom.comp (map ρ))
    (P : Ideal (MvPolynomial σ A)) [P.IsPrime] (hP : P.comap C = RingHom.ker ρ) :
    Module.Finite P.ResidueField (P.Fiber (MvPolynomial τ A)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M : Finset (MvPolynomial τ K),
      ∀ y, ∃ c : MvPolynomial τ K → MvPolynomial σ K, ∑ m ∈ M, φ (c m) * m = y := by
    let := φ.toRingHom.toAlgebra
    obtain ⟨M, hM⟩ := Module.finite_def.mp hφ
    refine ⟨M, fun y => ?_⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hM ▸ Submodule.mem_top (x := y))
    exact ⟨c, hc⟩
  obtain ⟨b₀, hb₀, hℓ⟩ := exists_C_mul_mem_range_map ρ hρ M
  choose! ℓ hℓ using hℓ
  set κ := P.ResidueField
  set F := P.Fiber (MvPolynomial τ A)
  let ι : MvPolynomial τ A →ₐ[MvPolynomial σ A] F := Algebra.TensorProduct.includeRight
  have hres : ∀ u : A, algebraMap (MvPolynomial σ A) κ (C u) = 0 ↔ ρ u = 0 := by
    intro u
    rw [Ideal.algebraMap_residueField_eq_zero, ← RingHom.mem_ker, ← hP, Ideal.mem_comap]
  have hιC : ∀ u : A, ι (C u) = algebraMap κ F (algebraMap (MvPolynomial σ A) κ (C u)) := by
    intro u
    rw [← IsScalarTower.algebraMap_apply, ← AlgHom.commutes ι]
    exact congrArg ι (IsScalarTower.algebraMap_apply A (MvPolynomial σ A) (MvPolynomial τ A) u)
  have hker : ∀ z, map ρ z = 0 → ι z = 0 := by
    intro z hz
    have : Ideal.map C (RingHom.ker ρ) ≤ RingHom.ker ι.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro u hu
      rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hιC,
        (hres u).mpr hu, map_zero]
    apply this
    apply (mem_extendedCoefficientIdeal_iff (RingHom.ker ρ) z).mpr
    intro m
    change ρ (z.coeff m) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (coeff m) hz
  set N : Submodule κ F := Submodule.span κ ((M.image (fun m => ι (ℓ m)) : Finset F) : Set F)
  have key : ∀ a, ι a ∈ N := by
    intro a
    obtain ⟨c, hc⟩ := hM (map ρ a)
    obtain ⟨b₁, hb₁, hd⟩ := exists_C_mul_mem_range_map ρ hρ (M.image c)
    choose! d hd using hd
    set z := C (b₀ * b₁) * a -
      ∑ m ∈ M, algebraMap (MvPolynomial σ A) (MvPolynomial τ A) (d (c m)) * ℓ m
    have hz : map ρ z = 0 := by
      have h1 : ∀ m ∈ M, map ρ (algebraMap (MvPolynomial σ A) (MvPolynomial τ A) (d (c m)) * ℓ m)
          = C (ρ b₀ * ρ b₁) * (φ (c m) * m) := by
        intro m hm
        rw [map_mul, ← RingHom.comp_apply, hcomm, RingHom.comp_apply,
          hd _ (Finset.mem_image_of_mem c hm), hℓ m hm]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
        rw [show φ (C (ρ b₁)) = C (ρ b₁) from φ.commutes (ρ b₁)]
        ring
      rw [map_sub, map_sum, Finset.sum_congr rfl h1, ← Finset.mul_sum, hc, map_mul, map_C,
        map_mul, C_mul, sub_self]
    set u := algebraMap (MvPolynomial σ A) κ (C (b₀ * b₁))
    have hu : u ≠ 0 := by
      rw [Ne, hres, map_mul]
      exact mul_ne_zero hb₀ hb₁
    have h2 : u • ι a = ∑ m ∈ M, algebraMap (MvPolynomial σ A) κ (d (c m)) • ι (ℓ m) := by
      have hsplit : C (b₀ * b₁) * a = z +
          ∑ m ∈ M, algebraMap (MvPolynomial σ A) (MvPolynomial τ A) (d (c m)) * ℓ m := by
        simp only [z, sub_add_cancel]
      calc u • ι a = algebraMap κ F u * ι a := Algebra.smul_def u (ι a)
        _ = ι (C (b₀ * b₁) * a) := by rw [map_mul, hιC]
        _ = _ := by
          rw [hsplit, map_add, hker z hz, zero_add, map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_mul, AlgHom.commutes, IsScalarTower.algebraMap_apply (MvPolynomial σ A) κ F]
          exact (Algebra.smul_def _ _).symm
    rw [← inv_smul_smul₀ hu (ι a), h2]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
  refine ⟨⟨M.image (fun m => ι (ℓ m)), eq_top_iff.mpr ?_⟩⟩
  intro x _
  refine TensorProduct.induction_on x (Submodule.zero_mem _) ?_ ?_
  · intro c a
    rw [show c ⊗ₜ[MvPolynomial σ A] a = c • ι a by
      rw [show ι a = 1 ⊗ₜ a from rfl, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (key a)
  · intro x y hx hy
    exact add_mem hx hy

/-- The quasi-finiteness step of Stacks 0520: with the hypotheses of `module_finite_fiber` on
`Φ : A[σ] → A[τ]` at the prime below a prime `Q` of `A[τ]`, some `G ∉ Q` makes
`A[σ] → A[τ]_G` quasi-finite. -/
theorem exists_notMem_quasiFinite_away {A K σ τ : Type*} [CommRing A] [Field K] [Finite τ]
    (ρ : A →+* K) (hρ : ∀ c : K, ∃ b, ρ b ≠ 0 ∧ ρ b * c ∈ ρ.range)
    (Φ : MvPolynomial σ A →ₐ[A] MvPolynomial τ A)
    (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K) (hφ : φ.toRingHom.Finite)
    (hcomm : (map ρ).comp Φ.toRingHom = φ.toRingHom.comp (map ρ))
    (Q : Ideal (MvPolynomial τ A)) [Q.IsPrime]
    (hQ : (Q.comap Φ.toRingHom).comap C = RingHom.ker ρ) :
    ∃ G ∉ Q,
      ((algebraMap (MvPolynomial τ A) (Localization.Away G)).comp Φ.toRingHom).QuasiFinite := by
  let := Φ.toRingHom.toAlgebra
  have : IsScalarTower A (MvPolynomial σ A) (MvPolynomial τ A) :=
    IsScalarTower.of_algebraMap_eq fun a => (Φ.commutes a).symm
  have : Algebra.FiniteType (MvPolynomial σ A) (MvPolynomial τ A) :=
    Algebra.FiniteType.of_restrictScalars_finiteType A _ _
  have : Module.Finite (Q.under (MvPolynomial σ A)).ResidueField
      ((Q.under (MvPolynomial σ A)).Fiber (MvPolynomial τ A)) :=
    module_finite_fiber ρ hρ φ hφ hcomm _ hQ
  obtain ⟨G, hG, hqf⟩ :=
    RelativeDimensionResidueFiber431.exists_quasiFinite_localization_of_finite_fiber
      (MvPolynomial σ A) (MvPolynomial τ A) Q ‹Module.Finite
        (Q.under (MvPolynomial σ A)).ResidueField
        ((Q.under (MvPolynomial σ A)).Fiber (MvPolynomial τ A))›
  refine ⟨G, hG, ?_⟩
  rwa [← RingHom.quasiFinite_algebraMap,
    IsScalarTower.algebraMap_eq (MvPolynomial σ A) (MvPolynomial τ A) (Localization.Away G)] at hqf

end CodexAIGC.Stacks.PolynomialSpecializationFiber431

#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.mem_extendedCoefficientIdeal_iff
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.comap_coefficientMap_span_variables
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.exists_mul_mem_range_finset
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.exists_map_eq_C_mul
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.exists_C_mul_mem_range_map
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.module_finite_fiber
#print axioms CodexAIGC.Stacks.PolynomialSpecializationFiber431.exists_notMem_quasiFinite_away
