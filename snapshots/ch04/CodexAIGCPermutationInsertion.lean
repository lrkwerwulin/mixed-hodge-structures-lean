import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
open Equiv Equiv.Perm
open scoped BigOperators

namespace CodexAIGC.PermutationInsertion

variable {n : ℕ}

private def shift (i : Fin (n + 1)) : Perm (Fin n) ≃ Perm (Fin n) :=
  Fin.cases (Equiv.refl _) (fun j => Equiv.mulLeft j.cycleRange.symm) i

/-- A permutation is determined by its first value and the order of the remaining
values in the increasing enumeration of its complement. -/
def insert : (Σ _ : Fin (n + 1), Perm (Fin n)) ≃ Perm (Fin (n + 1)) :=
  (Equiv.sigmaCongrRight shift).trans
    ((Equiv.sigmaEquivProd _ _).trans Equiv.Perm.decomposeFin.symm)

private theorem insert_def (i : Fin (n + 1)) (s : Perm (Fin n)) :
    insert ⟨i,s⟩ = Equiv.Perm.decomposeFin.symm (i, shift i s) := rfl

@[simp] theorem insert_zero (i : Fin (n + 1)) (s : Perm (Fin n)) :
    insert ⟨i,s⟩ 0 = i := by
  rw [insert_def, Equiv.Perm.decomposeFin_symm_apply_zero]

@[simp] theorem insert_succ (i : Fin (n + 1)) (s : Perm (Fin n)) (j : Fin n) :
    insert ⟨i,s⟩ j.succ = i.succAbove (s j) := by
  rw [insert_def, Equiv.Perm.decomposeFin_symm_apply_succ]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [shift]
  · change swap 0 k.succ (k.cycleRange.symm (s j)).succ = k.succ.succAbove (s j)
    rw [← Fin.succAbove_cycleRange, Equiv.apply_symm_apply]

theorem sign_insert (i : Fin (n + 1)) (s : Perm (Fin n)) :
    Perm.sign (insert ⟨i,s⟩) = (-1) ^ i.val * Perm.sign s := by
  rw [insert_def, Equiv.Perm.decomposeFin.symm_sign]
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [shift]
  · change (if k.succ = 0 then 1 else -1) * Perm.sign (k.cycleRange.symm * s) = _
    simp only [Fin.succ_ne_zero, if_false, map_mul, Perm.sign_symm, Fin.sign_cycleRange,
      Fin.val_succ, pow_succ]
    ac_rfl

/-- Signed alternation over all tuples decomposes into the choice of the first
entry and signed alternation over the remaining entries. -/
theorem sum_head {E R : Type*} [Semiring R] (weight : ℤˣ →* R)
    (v : Fin (n + 1) → E) (F : E → (Fin n → E) → R) :
    (∑ s : Perm (Fin (n + 1)), weight (Perm.sign s) *
      F (v (s 0)) (fun j => v (s j.succ))) =
    ∑ i : Fin (n + 1), (weight (-1))^i.val * ∑ s : Perm (Fin n),
      weight (Perm.sign s) * F (v i) (fun j => i.removeNth v (s j)) := by
  rw [← Equiv.sum_comp insert
    (fun s : Perm (Fin (n + 1)) => weight (Perm.sign s) * F (v (s 0)) (fun j => v (s j.succ)))]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [insert_zero, insert_succ, sign_insert,
    Fin.removeNth, map_mul, map_pow, mul_assoc]

/-- Moving a prescribed slot to the front of the tuple transfers the sign
of its rotation to the permutation weight. -/
theorem sum_move_head {E R : Type*} [Semiring R] (weight : ℤˣ →* R)
    (v : Fin (n + 1) → E) (F : E → (Fin n → E) → R) (i : Fin (n + 1)) :
    (∑ s : Perm (Fin (n + 1)), weight (Perm.sign s) * (weight (-1))^i.val *
      F (v (s i)) (fun j => i.removeNth (v ∘ s) j)) =
    ∑ s : Perm (Fin (n + 1)), weight (Perm.sign s) *
      F (v (s 0)) (fun j => v (s j.succ)) := by
  let H (s : Perm (Fin (n + 1))) :=
    weight (Perm.sign s) * F (v (s 0)) (fun j => v (s j.succ))
  calc
    _ = ∑ s : Perm (Fin (n + 1)), H ((Equiv.mulRight i.cycleRange.symm) s) := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      change _ = weight (Perm.sign (s * i.cycleRange.symm)) *
        F (v ((s * i.cycleRange.symm) 0)) (fun j => v ((s * i.cycleRange.symm) j.succ))
      simp only [map_mul, Perm.sign_symm, Fin.sign_cycleRange, map_pow, Perm.mul_apply,
        Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, Fin.removeNth, Function.comp_apply]
    _ = _ := Equiv.sum_comp (Equiv.mulRight i.cycleRange.symm) H

end CodexAIGC.PermutationInsertion

#print axioms CodexAIGC.PermutationInsertion.insert_succ
#print axioms CodexAIGC.PermutationInsertion.sign_insert


#print axioms CodexAIGC.PermutationInsertion.sum_head

#print axioms CodexAIGC.PermutationInsertion.sum_move_head
