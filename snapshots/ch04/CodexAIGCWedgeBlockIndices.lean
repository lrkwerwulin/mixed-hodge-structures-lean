import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace CodexAIGC.WedgeBlockIndices

theorem leftDegree (p q : ℕ) : p + 1 + q = p + q + 1 := by omega

def leftSlot (p q : ℕ) (i : Fin (p + 1)) : Fin (p + q + 1) :=
  Fin.cast (leftDegree p q) (Fin.castAdd q i)

@[simp] theorem leftSlot_val (p q : ℕ) (i : Fin (p + 1)) :
    (leftSlot p q i).val = i.val := rfl

theorem remove_left_left {p q : ℕ} (i : Fin (p + 1)) (j : Fin p) :
    (leftSlot p q i).succAbove (Fin.castAdd q j) = leftSlot p q (i.succAbove j) := by
  by_cases h : j.castSucc < i
  · have h' : (Fin.castAdd q j).castSucc < leftSlot p q i := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · have h' : leftSlot p q i ≤ (Fin.castAdd q j).castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    rfl

theorem remove_left_right {p q : ℕ} (i : Fin (p + 1)) (j : Fin q) :
    (leftSlot p q i).succAbove (Fin.natAdd p j) =
      Fin.cast (leftDegree p q) (Fin.natAdd (p + 1) j) := by
  have h : leftSlot p q i ≤ (Fin.natAdd p j).castSucc := by
    change i.val ≤ p + j.val
    have hi := i.isLt
    omega
  rw [Fin.succAbove_of_le_castSucc _ _ h]
  apply Fin.ext
  change p + j.val + 1 = p + 1 + j.val
  omega

theorem remove_right_left {p q : ℕ} (i : Fin (q + 1)) (j : Fin p) :
    (Fin.natAdd p i).succAbove (Fin.castAdd q j) = Fin.castAdd (q + 1) j := by
  have h : (Fin.castAdd q j).castSucc < Fin.natAdd p i := by
    change j.val < p + i.val
    have hj := j.isLt
    omega
  rw [Fin.succAbove_of_castSucc_lt _ _ h]
  rfl

theorem remove_right_right {p q : ℕ} (i : Fin (q + 1)) (j : Fin q) :
    (Fin.natAdd p i).succAbove (Fin.natAdd p j) = Fin.natAdd p (i.succAbove j) := by
  by_cases h : j.castSucc < i
  · have h' : (Fin.natAdd p j).castSucc < Fin.natAdd p i := by
      exact Nat.add_lt_add_left h p
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · have h' : Fin.natAdd p i ≤ (Fin.natAdd p j).castSucc := by
      exact Nat.add_le_add_left (le_of_not_gt h) p
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    apply Fin.ext
    change p + j.val + 1 = p + (j.val + 1)
    omega

end CodexAIGC.WedgeBlockIndices

#print axioms CodexAIGC.WedgeBlockIndices.remove_left_left
#print axioms CodexAIGC.WedgeBlockIndices.remove_left_right
#print axioms CodexAIGC.WedgeBlockIndices.remove_right_left
#print axioms CodexAIGC.WedgeBlockIndices.remove_right_right

