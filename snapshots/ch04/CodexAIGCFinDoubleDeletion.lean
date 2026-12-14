import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace CodexAIGC.FinDoubleDeletion
variable {n : ℕ}

def swap (p : Fin (n+2) × Fin (n+1)) : Fin (n+2) × Fin (n+1) :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

theorem swap_swap (p : Fin (n+2) × Fin (n+1)) : swap (swap p) = p := by
  apply Prod.ext
  · exact Fin.succAbove_succAbove_predAbove p.1 p.2
  · exact Fin.predAbove_predAbove_succAbove p.1 p.2

theorem swap_ne (p : Fin (n+2) × Fin (n+1)) : swap p ≠ p := by
  intro h
  exact Fin.succAbove_ne p.1 p.2 (congrArg Prod.fst h)

theorem delete_swap (i : Fin (n+2)) (j : Fin (n+1)) (k : Fin n) :
    (i.succAbove j).succAbove ((j.predAbove i).succAbove k) =
      i.succAbove (j.succAbove k) :=
  Fin.succAbove_succAbove_succAbove_predAbove i j k

theorem sum_cancel {A : Type*} [AddCommGroup A]
    (f : Fin (n+2) → Fin (n+1) → A)
    (h : ∀ i j,f i j + f (i.succAbove j) (j.predAbove i) = 0) :
    ∑ i,∑ j,f i j = 0 := by
  rw [← Fintype.sum_prod_type (fun p : Fin (n+2) × Fin (n+1) => f p.1 p.2)]
  apply Finset.sum_ninvolution swap
  · intro p
    exact h p.1 p.2
  · intro p _
    exact swap_ne p
  · intro p
    exact Finset.mem_univ _
  · exact swap_swap

end CodexAIGC.FinDoubleDeletion
