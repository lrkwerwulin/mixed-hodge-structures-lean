import CodexAIGCWedgeExteriorDerivative
import CodexAIGCWedgeBlockIndices
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Equiv Equiv.Perm
open scoped BigOperators

namespace CodexAIGC.WedgeExteriorDerivative

open FiniteAlternatingWedge WedgeBlockIndices PermutationInsertion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {p q : ℕ}

private theorem cancel_factor (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) (z : ℂ) :
    ((n * m : ℕ) : ℂ)⁻¹ * ((n : ℂ) * z) = (m : ℂ)⁻¹ * z := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  simp only [Nat.cast_mul]
  field_simp [hn', hm']

set_option maxHeartbeats 650000 in
theorem wedge_extDeriv_left (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (v : Fin (p + q + 1) → E) :
    wedge (extDeriv a x) (b x) (v ∘ Fin.cast (leftDegree p q)) =
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ * alternatingSum (leftDerivative a b x) v := by
  let e := finCongr (leftDegree p q)
  let right (j : Fin q) := e (Fin.natAdd (p + 1) j)
  let value (s : Perm (Fin (p + q + 1))) := signWeight (Perm.sign s) *
    extDeriv a x (fun i => v (s (leftSlot p q i))) * b x (fun j => v (s (right j)))
  have hperms : wedge (extDeriv a x) (b x) (v ∘ Fin.cast (leftDegree p q)) =
      (((p + 1).factorial * q.factorial : ℕ) : ℂ)⁻¹ * ∑ s, value s := by
    rw [wedge_apply]
    congr 1
    rw [← Equiv.sum_comp (Equiv.permCongr e) value]
    apply Finset.sum_congr rfl
    intro s _
    have hleft (j : Fin (p + 1)) : leftSlot p q j = e (Fin.castAdd q j) := rfl
    simp only [value, Perm.sign_permCongr, signWeight_value, Equiv.permCongr_apply, hleft,
      right, Equiv.symm_apply_apply, Function.comp_apply]
    rfl
  have hvalue (s : Perm (Fin (p + q + 1))) :
      value s = ∑ i : Fin (p + 1), signWeight (Perm.sign s) * (-1 : ℂ)^i.val *
        leftDerivative a b x (v (s (leftSlot p q i)))
          (fun j => (leftSlot p q i).removeNth (v ∘ s) j) := by
    unfold value extDeriv
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp +unfoldPartialApp only [leftDerivative, Fin.removeNth, Function.comp_apply, remove_left_left,
      remove_left_right, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul, right, e, finCongr_apply]
    ring
  have hrotate (i : Fin (p + 1)) :
      (∑ s : Perm (Fin (p + q + 1)), signWeight (Perm.sign s) * (-1 : ℂ)^i.val *
        leftDerivative a b x (v (s (leftSlot p q i)))
          (fun j => (leftSlot p q i).removeNth (v ∘ s) j)) =
      alternatingSum (leftDerivative a b x) v := by
    exact (by simpa only [alternatingSum, signWeight_neg_one, leftSlot_val] using
      sum_move_head signWeight v (leftDerivative a b x) (leftSlot p q i))
  rw [hperms]
  simp_rw [hvalue]
  rw [Finset.sum_comm]
  simp_rw [hrotate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.factorial_succ, Nat.mul_assoc]
  exact cancel_factor (p + 1) (p.factorial * q.factorial) p.succ_ne_zero
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) _

set_option maxHeartbeats 650000 in
theorem wedge_extDeriv_right (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (v : Fin (p + q + 1) → E) :
    (-1 : ℂ)^p * wedge (a x) (extDeriv b x) v =
      ((p.factorial * q.factorial : ℕ) : ℂ)⁻¹ * alternatingSum (rightDerivative a b x) v := by
  let value (s : Perm (Fin (p + q + 1))) := signWeight (Perm.sign s) *
    a x (fun i => v (s (Fin.castAdd (q + 1) i))) * extDeriv b x (fun i => v (s (Fin.natAdd p i)))
  let N := ((p.factorial * (q + 1).factorial : ℕ) : ℂ)⁻¹
  have hvalue (s : Perm (Fin (p + q + 1))) :
      (-1 : ℂ)^p * value s =
        ∑ i : Fin (q + 1), signWeight (Perm.sign s) * (-1 : ℂ)^(p + i.val) *
          rightDerivative a b x (v (s (Fin.natAdd p i)))
            (fun j => (Fin.natAdd p i).removeNth (v ∘ s) j) := by
    unfold value extDeriv
    rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp +unfoldPartialApp only [rightDerivative, Fin.removeNth, Function.comp_apply, remove_right_left,
      remove_right_right, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one,
      smul_eq_mul, pow_add]
    ring
  have hrotate (i : Fin (q + 1)) :
      (∑ s : Perm (Fin (p + q + 1)), signWeight (Perm.sign s) * (-1 : ℂ)^(p + i.val) *
        rightDerivative a b x (v (s (Fin.natAdd p i)))
          (fun j => (Fin.natAdd p i).removeNth (v ∘ s) j)) =
      alternatingSum (rightDerivative a b x) v := by
    simpa only [alternatingSum, signWeight_neg_one, Fin.val_natAdd] using
      sum_move_head signWeight v (rightDerivative a b x) (Fin.natAdd p i)
  rw [wedge_apply]
  change (-1 : ℂ)^p * (N * ∑ s, value s) = _
  rw [mul_left_comm, Finset.mul_sum]
  simp_rw [hvalue]
  rw [Finset.sum_comm]
  simp_rw [hrotate]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, N]
  rw [Nat.factorial_succ, Nat.mul_left_comm p.factorial]
  exact cancel_factor (q + 1) (p.factorial * q.factorial) q.succ_ne_zero
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) _

/-- The graded Leibniz identity for the original finite-dimensional,
complex-valued wedge and the mathlib exterior derivative. -/
theorem leibniz (a : E → Alt p E) (b : E → Alt q E) (x : E)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (v : Fin (p + q + 1) → E) :
    extDeriv (fun y => wedge (a y) (b y)) x v =
      wedge (extDeriv a x) (b x) (v ∘ Fin.cast (leftDegree p q)) +
        (-1 : ℂ)^p * wedge (a x) (extDeriv b x) v := by
  rw [extDeriv_wedge_alternatingSum a b x ha hb, wedge_extDeriv_left, wedge_extDeriv_right, mul_add]

end CodexAIGC.WedgeExteriorDerivative

#print axioms CodexAIGC.WedgeExteriorDerivative.leibniz

