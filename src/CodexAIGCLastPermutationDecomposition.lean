import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.LastPermutationDecomposition
open Equiv
variable (p : ℕ)

def fromPair : Fin (p+1) × Perm (Fin p) ≃ Perm (Fin (p+1)) :=
  Equiv.Perm.decomposeFin.symm.trans (Equiv.permCongr (finRotate (p+1)).symm)

theorem rotate_castSucc (j : Fin p) : finRotate (p+1) j.castSucc = j.succ :=
  finRotate_of_lt j.isLt

theorem inverse_succ (j : Fin p) : (finRotate (p+1)).symm j.succ = j.castSucc := by
  apply (finRotate (p+1)).injective
  rw [Equiv.apply_symm_apply,rotate_castSucc]

theorem last_apply (k : Fin (p+1)) (s : Perm (Fin p)) :
    fromPair p (k,s) (Fin.last p) = (finRotate (p+1)).symm k := by
  change (finRotate (p+1)).symm
    (Equiv.Perm.decomposeFin.symm (k,s) (finRotate (p+1) (Fin.last p))) = _
  rw [finRotate_last,Equiv.Perm.decomposeFin_symm_apply_zero]

theorem zero_castSucc (s : Perm (Fin p)) (j : Fin p) :
    fromPair p (0,s) j.castSucc = (s j).castSucc := by
  change (finRotate (p+1)).symm
    (Equiv.Perm.decomposeFin.symm (0,s) (finRotate (p+1) j.castSucc)) = _
  rw [rotate_castSucc,Equiv.Perm.decomposeFin_symm_apply_succ]
  simp only [Equiv.swap_self,Equiv.refl_apply]
  exact inverse_succ p (s j)

theorem zero_last (s : Perm (Fin p)) : fromPair p (0,s) (Fin.last p) = Fin.last p := by
  rw [last_apply]
  apply (finRotate (p+1)).injective
  rw [Equiv.apply_symm_apply,finRotate_last]

theorem sign (k : Fin (p+1)) (s : Perm (Fin p)) :
    Perm.sign (fromPair p (k,s)) = (if k = 0 then 1 else -1) * Perm.sign s := by
  exact (Equiv.Perm.sign_permCongr (finRotate (p+1)).symm
    (Equiv.Perm.decomposeFin.symm (k,s))).trans (Equiv.Perm.decomposeFin.symm_sign k s)

theorem snoc_last {E : Type} (v : Fin p → E) (w : E) (k : Fin (p+1)) (s : Perm (Fin p)) :
    (Fin.snoc v w : Fin (p+1) → E) (fromPair p (k,s) (Fin.last p)) =
      (Fin.cons w v : Fin (p+1) → E) k := by
  rw [last_apply,Fin.snoc_eq_cons_rotate]
  simp only [Equiv.apply_symm_apply]

theorem snoc_first {E : Type} (v : Fin p → E) (w : E) (s : Perm (Fin p)) :
    (fun j : Fin p => (Fin.snoc v w : Fin (p+1) → E) (fromPair p (0,s) j.castSucc)) = v ∘ s := by
  funext j
  rw [zero_castSucc,Fin.snoc_castSucc]
  rfl

end CodexAIGC.LastPermutationDecomposition
