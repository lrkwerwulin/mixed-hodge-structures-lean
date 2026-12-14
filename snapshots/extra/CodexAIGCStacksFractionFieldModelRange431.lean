import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.Ring

/-!
SPDX-License-Identifier: Apache-2.0
Unfrozen source-only draft of the exact-c496 IntegralModel fraction-field range producer.
The complete original theorem header and proof body are retained, including the actual
psi.toAlgebra action. There is no dependency on pending GenericResidueInput24 or EssFiniteType5.
No model existence, geometric-integrality conclusion,0559, kernel or native result is asserted.
-/

noncomputable section
set_option autoImplicit false
open scoped nonZeroDivisors

theorem IsFractionRing.of_adjoin_eq_top_of_isFractionRing {A K L B : Type*} [CommRing A]
    [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L]
    [CommRing B] (ψ : B →+* L) (hψ : Function.Injective ψ) {ι : Type*} (v : ι → L)
    (hv : IntermediateField.adjoin K (Set.range v) = ⊤)
    (hA : ∀ a : A, ((algebraMap K L).comp (algebraMap A K)) a ∈ Set.range ψ)
    (hvr : Set.range v ⊆ Set.range ψ) :
    letI := ψ.toAlgebra
    IsFractionRing B L := by
  let _ := ψ.toAlgebra
  set ρ : A →+* L := (algebraMap K L).comp (algebraMap A K) with hρ
  have hmem : ∀ b : B, algebraMap B L b = ψ b := fun _ ↦ rfl
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).mpr hψ
  have hrmul : ∀ x y : L, x ∈ Set.range ψ → y ∈ Set.range ψ → x * y ∈ Set.range ψ :=
    fun _ _ hx hy ↦ ψ.range.mul_mem hx hy
  have hradd : ∀ x y : L, x ∈ Set.range ψ → y ∈ Set.range ψ → x + y ∈ Set.range ψ :=
    fun _ _ hx hy ↦ ψ.range.add_mem hx hy
  have hρ0 : ∀ a : A, a ≠ 0 → ρ a ≠ 0 := by
    intro a ha
    have h1 : algebraMap A K a ≠ 0 := by simpa [IsFractionRing.to_map_eq_zero_iff] using ha
    exact fun h ↦ h1 ((algebraMap K L).injective (by simpa [hρ] using h))
  -- Every polynomial expression in the `v i` over `K` has a denominator in `A`.
  have key : ∀ x ∈ Algebra.adjoin K (Set.range v), ∃ a : A, a ≠ 0 ∧ ρ a * x ∈ Set.range ψ := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simpa using hvr hy⟩
    | algebraMap r =>
      obtain ⟨x₀, y₀, hy₀, hxy⟩ := IsFractionRing.div_surjective (A := A) r
      have hy₀' : algebraMap A K y₀ ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy₀
      refine ⟨y₀, mem_nonZeroDivisors_iff_ne_zero.mp hy₀, ?_⟩
      have : ρ y₀ * algebraMap K L r = ρ x₀ := by
        rw [hρ, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← hxy,
          mul_div_cancel₀ _ hy₀']
      rw [this]
      exact hA x₀
    | add x y hx hy hx' hy' =>
      obtain ⟨a₁, ha₁, h₁⟩ := hx'
      obtain ⟨a₂, ha₂, h₂⟩ := hy'
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, ?_⟩
      have heq : ρ (a₁ * a₂) * (x + y) = ρ a₂ * (ρ a₁ * x) + ρ a₁ * (ρ a₂ * y) := by
        rw [map_mul]
        ring
      rw [heq]
      exact hradd _ _ (hrmul _ _ (hA a₂) h₁) (hrmul _ _ (hA a₁) h₂)
    | mul x y hx hy hx' hy' =>
      obtain ⟨a₁, ha₁, h₁⟩ := hx'
      obtain ⟨a₂, ha₂, h₂⟩ := hy'
      refine ⟨a₁ * a₂, mul_ne_zero ha₁ ha₂, ?_⟩
      have heq : ρ (a₁ * a₂) * (x * y) = (ρ a₁ * x) * (ρ a₂ * y) := by
        rw [map_mul]
        ring
      rw [heq]
      exact hrmul _ _ h₁ h₂
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  have hz : z ∈ IntermediateField.adjoin K (Set.range v) := by simp [hv]
  obtain ⟨x, hx, y, hy, hxy⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨a₁, ha₁, b₁, hb₁⟩ := key x hx
  obtain ⟨a₂, ha₂, b₂, hb₂⟩ := key y hy
  obtain ⟨e₁, he₁⟩ := hA a₁
  obtain ⟨e₂, he₂⟩ := hA a₂
  refine ⟨b₁ * e₂, b₂ * e₁, ?_⟩
  have h1 : ψ (b₁ * e₂) = (ρ a₁ * ρ a₂) * x := by
    rw [map_mul, hb₁, he₂]
    ring
  have h2 : ψ (b₂ * e₁) = (ρ a₁ * ρ a₂) * y := by
    rw [map_mul, hb₂, he₁]
    ring
  rw [hmem, hmem, h1, h2, mul_div_mul_left _ _ (mul_ne_zero (hρ0 _ ha₁) (hρ0 _ ha₂)), hxy]


end

#print axioms IsFractionRing.of_adjoin_eq_top_of_isFractionRing
