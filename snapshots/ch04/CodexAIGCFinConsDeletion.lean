import Mathlib.Data.Fin.Tuple.Basic

set_option autoImplicit false
namespace CodexAIGC.FinConsDeletion
variable {M : Type*}

theorem delete_zero (n : ℕ) (x : M) (f : Fin n → M) :
    (fun j : Fin n => (Fin.cons x f : Fin (n+1) → M) ((0 : Fin (n+1)).succAbove j)) = f := by
  funext j
  rfl

theorem delete_succ (n : ℕ) (x : M) (f : Fin (n+1) → M) (i : Fin (n+1)) :
    (fun j : Fin (n+1) => (Fin.cons x f : Fin (n+2) → M) (i.succ.succAbove j)) =
      (Fin.cons x (fun j : Fin n => f (i.succAbove j)) : Fin (n+1) → M) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [Fin.succ_succAbove_zero,Fin.cons_zero]
  · simp only [Fin.succ_succAbove_succ,Fin.cons_succ]

end CodexAIGC.FinConsDeletion
