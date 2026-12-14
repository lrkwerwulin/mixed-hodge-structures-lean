import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.FinDeletionEquiv
variable {n : ℕ}

def move (i : Fin (n+1)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans (finSuccEquiv' i).symm

theorem move_zero (i : Fin (n+1)) : move i 0=i := by
  simp [move]

theorem move_succ (i : Fin (n+1)) (j : Fin n) : move i j.succ=i.succAbove j := by
  have h := finSuccEquiv'_succAbove (0 : Fin (n+1)) j
  simp only [Fin.zero_succAbove] at h
  simp only [move,Equiv.trans_apply,h,finSuccEquiv'_symm_some]

def punctured (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) :
    {j : Fin (n+1) // j ≠ i} ≃ {j : Fin (n+1) // j ≠ e i} where
  toFun j := ⟨e j.val,fun h => j.property (e.injective h)⟩
  invFun j := ⟨e.symm j.val,by
    intro h
    apply j.property
    exact (e.apply_symm_apply j.val).symm.trans (congrArg e h)⟩
  left_inv j := by ext;simp
  right_inv j := by ext;simp

def remove (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) : Equiv.Perm (Fin n) :=
  ((finSuccAboveEquiv i).trans (punctured e i)).trans (finSuccAboveEquiv (e i)).symm

theorem remove_spec (e : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) (j : Fin n) :
    (e i).succAbove (remove e i j)=e (i.succAbove j) := by
  exact congrArg Subtype.val ((finSuccAboveEquiv (e i)).apply_symm_apply
    (punctured e i (finSuccAboveEquiv i j)))

end CodexAIGC.FinDeletionEquiv
