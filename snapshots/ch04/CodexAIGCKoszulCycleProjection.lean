import CodexAIGCKoszulEuler
import CodexAIGCKoszulEulerPolynomial
import CodexAIGCKoszulProjectionSpanning
import CodexAIGCSymmetricExteriorSquareZero
import Mathlib.Algebra.Module.NatInt

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace CodexAIGC.KoszulCycleProjection

open SymmetricExteriorDifferential KoszulContraction KoszulEulerPolynomial

variable {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- Remove the two parts paired by the linear differential. -/
def projection (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] M) (a q : ℕ) :
    SymmetricPower ℚ (Fin a) M ⊗[ℚ] (⋀[ℚ]^q N) →ₗ[ℚ]
      SymmetricPower ℚ (Fin a) M ⊗[ℚ] (⋀[ℚ]^q N) :=
  TensorProduct.map (SymmetricPowerMap.map (ι := Fin a) (LinearMap.id - g.comp f))
    (exteriorPower.map q (LinearMap.id - f.comp g))

set_option maxHeartbeats 450000 in
theorem filter_eq_projection_of_eigen (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] M)
    (hf : ∀ x, f (g (f x)) = f x) (hg : ∀ y, g (f (g y)) = g y) (a q : ℕ)
    (E : SymmetricPower ℚ (Fin a) M ⊗[ℚ] (⋀[ℚ]^q N) →ₗ[ℚ]
      SymmetricPower ℚ (Fin a) M ⊗[ℚ] (⋀[ℚ]^q N))
    (heigen : ∀ (v : Fin a → M) (y : Fin q → N) (I : Fin a → Bool) (J : Fin q → Bool),
      (∀ i, g (f (v i)) = if I i then v i else 0) →
      (∀ j, f (g (y j)) = if J j then y j else 0) →
      let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y
      E z = ((Finset.univ.filter fun i => I i).card + (Finset.univ.filter fun j => J j).card) • z) :
    filter E (a+q) = projection f g a q := by
  classical
  let P := g.comp f
  let Q := f.comp g
  apply KoszulProjectionSpanning.linearMap_ext a q P Q
    (fun x => congrArg g (hf x)) (fun y => congrArg f (hg y))
  intro v y I J hv hy
  let z := SymmetricPower.tprod ℚ v ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y
  let I₁ := Finset.univ.filter (fun i => I i)
  let J₁ := Finset.univ.filter (fun j => J j)
  let n := I₁.card + J₁.card
  have he : E z = (n : ℚ) • z := by
    rw [Nat.cast_smul_eq_nsmul]
    exact heigen v y I J hv hy
  have hn : n ≤ a+q := by
    exact Nat.add_le_add (by simpa [I₁] using Finset.card_filter_le (s := Finset.univ) (fun i => I i))
      (by simpa [J₁] using Finset.card_filter_le (s := Finset.univ) (fun j => J j))
  let v₀ (i : Fin a) := v i - P (v i)
  let y₀ (j : Fin q) := y j - Q (y j)
  have hp : projection f g a q z =
      SymmetricPower.tprod ℚ v₀ ⊗ₜ[ℚ] exteriorPower.ιMulti ℚ q y₀ := by
    simp only [projection, z, TensorProduct.map_tmul, SymmetricPowerMap.map_tprod,
      exteriorPower.map_apply_ιMulti]
    rfl
  change filter E _ z = projection f g a q z
  rw [hp]
  by_cases hzero : n = 0
  · have hI : I₁.card = 0 := by dsimp [n] at hzero; omega
    have hJ : J₁.card = 0 := by dsimp [n] at hzero; omega
    have hv₀ : v₀ = v := by
      funext i
      have hi : I i ≠ true := by
        intro h
        have hm : i ∈ I₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simpa [Finset.card_eq_zero.mp hI] using hm
      change v i - P (v i) = v i
      rw [hv, if_neg hi, sub_zero]
    have hy₀ : y₀ = y := by
      funext j
      have hj : J j ≠ true := by
        intro h
        have hm : j ∈ J₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        simpa [Finset.card_eq_zero.mp hJ] using hm
      change y j - Q (y j) = y j
      rw [hy, if_neg hj, sub_zero]
    have hE : E z = 0 := by rw [he, hzero, Nat.cast_zero, zero_smul]
    rw [filter_zero_eigen E _ z hE, hv₀, hy₀]
  · rw [filter_positive_eigen E _ n (by omega) hn z he]
    have hpos : 0 < I₁.card ∨ 0 < J₁.card := by dsimp [n] at hzero; omega
    rcases hpos with hI | hJ
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hI
      have hz : v₀ i = 0 := by
        change v i - P (v i) = 0
        rw [hv, if_pos (Finset.mem_filter.mp hi).2, sub_self]
      rw [(SymmetricPower.tprod ℚ).map_coord_zero i hz, TensorProduct.zero_tmul]
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp hJ
      have hz : y₀ j = 0 := by
        change y j - Q (y j) = 0
        rw [hy, if_pos (Finset.mem_filter.mp hj).2, sub_self]
      rw [(exteriorPower.ιMulti ℚ q).map_coord_zero j hz, TensorProduct.tmul_zero]

theorem filter_eq_projection (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] M)
    (hf : ∀ x, f (g (f x)) = f x) (hg : ∀ y, g (f (g y)) = g y) (a q : ℕ) :
    filter ((d f (a+1) q).comp (contract g (a+1) q) +
      (contract g a (q+1)).comp (d f a (q+1))) (a+1+(q+1)) = projection f g (a+1) (q+1) :=
  filter_eq_projection_of_eigen f g hf hg (a+1) (q+1) _
    (KoszulEuler.cartan_eigen_pure f g a q)

/-- Every interior cycle is homologous to its component using only kernel
and cokernel factors. -/
theorem cycle_sub_projection_mem_range (f : M →ₗ[ℚ] N) (g : N →ₗ[ℚ] M)
    (hf : ∀ x, f (g (f x)) = f x) (hg : ∀ y, g (f (g y)) = g y) (a q : ℕ)
    (z : SymmetricPower ℚ (Fin (a+1)) M ⊗[ℚ] (⋀[ℚ]^(q+1) N))
    (hz : d f a (q+1) z = 0) :
    z - projection f g (a+1) (q+1) z ∈ (d f (a+1) q).range := by
  let E := (d f (a+1) q).comp (contract g (a+1) q) +
    (contract g a (q+1)).comp (d f a (q+1))
  have h := KoszulEulerPolynomial.cycle_sub_filter_mem_range (d f (a+1) q) (d f a (q+1))
    (contract g (a+1) q) (contract g a (q+1)) E (d_comp_d f a q) rfl (a+1+(q+1)) z hz
  rw [show filter E (a+1+(q+1)) = projection f g (a+1) (q+1) from
    filter_eq_projection f g hf hg a q] at h
  exact h

end CodexAIGC.KoszulCycleProjection

#print axioms CodexAIGC.KoszulCycleProjection.cycle_sub_projection_mem_range

#print axioms CodexAIGC.KoszulCycleProjection.filter_eq_projection_of_eigen
