import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace CodexAIGC.KoszulEulerPolynomial

variable {U V W : Type*} [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The polynomial `∏_{r=1}^p (1 - X/r)` evaluated at an endomorphism. -/
def filter (E : V →ₗ[ℚ] V) : ℕ → V →ₗ[ℚ] V
  | 0 => LinearMap.id
  | n+1 => (LinearMap.id - ((↑(n+1) : ℚ)⁻¹) • E).comp (filter E n)

theorem filter_eigen (E : V →ₗ[ℚ] V) (p : ℕ) (c : ℚ) (z : V) (hz : E z = c • z) :
    filter E p z =
      (∏ i ∈ Finset.range p, (1-(↑(i+1) : ℚ)⁻¹*c)) • z := by
  induction p with
  | zero => simp [filter]
  | succ n ih =>
      change filter E n z - ((↑(n+1) : ℚ)⁻¹) • E (filter E n z) = _
      rw [ih, map_smul, hz]
      simp only [smul_smul, Finset.prod_range_succ]
      rw [← sub_smul]
      congr 1 <;> ring

theorem filter_zero_eigen (E : V →ₗ[ℚ] V) (p : ℕ) (z : V) (hz : E z = 0) :
    filter E p z = z := by
  rw [filter_eigen E p 0 z (by simpa)]
  simp

theorem filter_positive_eigen (E : V →ₗ[ℚ] V) (p r : ℕ) (hr : 0 < r) (hp : r ≤ p) (z : V)
    (hz : E z = (r : ℚ) • z) : filter E p z = 0 := by
  have hmem : r-1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have hrat : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have hzero : (1-(↑((r-1)+1) : ℚ)⁻¹*(r : ℚ)) = 0 := by
    rw [Nat.sub_add_cancel (by omega), inv_mul_cancel₀ hrat, sub_self]
  rw [filter_eigen E p _ z hz,
    Finset.prod_eq_zero hmem hzero, zero_smul]

/-- A perturbation of the identity by the homotopy anticommutator acts as the
identity on a class of cycles. This form uses ordinary linear ranges. -/
theorem cycle_sub_filter_mem_range (d₀ : U →ₗ[ℚ] V) (d₁ : V →ₗ[ℚ] W)
    (h₀ : V →ₗ[ℚ] U) (h₁ : W →ₗ[ℚ] V) (E : V →ₗ[ℚ] V)
    (hd : d₁.comp d₀ = 0) (he : E = d₀.comp h₀ + h₁.comp d₁)
    (p : ℕ) (z : V) (hz : d₁ z = 0) :
    z-filter E p z ∈ LinearMap.range d₀ := by
  induction p with
  | zero => simp [filter]
  | succ n ih =>
      let w := filter E n z
      have hzw : z - w ∈ d₀.range := ih
      have hw : d₁ w = 0 := by
        obtain ⟨y, hy⟩ := hzw
        have hc := LinearMap.congr_fun hd y
        change d₁ (d₀ y) = 0 at hc
        rw [hy, map_sub, hz, zero_sub, neg_eq_zero] at hc
        exact hc
      have hE : E w = d₀ (h₀ w) := by
        rw [he]
        change d₀ (h₀ w) + h₁ (d₁ w) = _
        rw [hw, map_zero, add_zero]
      have hm : ((↑(n+1) : ℚ)⁻¹) • E w ∈ d₀.range := by
        rw [hE]
        exact Submodule.smul_mem d₀.range _ (LinearMap.mem_range_self _ _)
      change z - (w - ((↑(n+1) : ℚ)⁻¹) • E w) ∈ d₀.range
      rw [sub_sub_eq_add_sub, add_comm z, add_sub_assoc]
      exact Submodule.add_mem d₀.range hm hzw

end CodexAIGC.KoszulEulerPolynomial

#print axioms CodexAIGC.KoszulEulerPolynomial.filter_positive_eigen
#print axioms CodexAIGC.KoszulEulerPolynomial.cycle_sub_filter_mem_range
