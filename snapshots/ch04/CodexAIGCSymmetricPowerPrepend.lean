import CodexAIGCSymmetricPowerUniversal
import CodexAIGCFinDeletionEquiv
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace CodexAIGC.SymmetricPowerPrepend
universe u
variable {R : Type} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

def fixFirst {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' 0).trans ((Equiv.optionCongr e).trans (finSuccEquiv' 0).symm)

theorem fixFirst_zero {n : ℕ} (e : Equiv.Perm (Fin n)) : fixFirst e 0 = 0 := by
  simp [fixFirst]

theorem fixFirst_succ {n : ℕ} (e : Equiv.Perm (Fin n)) (i : Fin n) :
    fixFirst e i.succ = (e i).succ := by
  have h := finSuccEquiv'_succAbove (0 : Fin (n+1)) i
  simp only [Fin.zero_succAbove] at h
  simp [fixFirst,h]

def pure (n : ℕ) (x : M) : MultilinearMap R (fun _ : Fin n => M)
    (SymmetricPower R (Fin (n+1)) M) :=
  (SymmetricPower.tprod R).curryLeft x

theorem pure_apply (n : ℕ) (x : M) (f : Fin n → M) :
    pure n x f = SymmetricPower.tprod R (Fin.cons x f) := rfl

theorem symmetric (n : ℕ) (x : M) (e : Equiv.Perm (Fin n)) (f : Fin n → M) :
    pure (R := R) n x (fun i => f (e i)) = pure n x f := by
  rw [pure_apply,pure_apply]
  have hf : (fun i : Fin (n+1) => (Fin.cons x f : Fin (n+1) → M) (fixFirst e i)) =
      (Fin.cons x (fun i : Fin n => f (e i)) : Fin (n+1) → M) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [fixFirst_zero,Fin.cons_zero,Fin.cons_zero]
    · rw [fixFirst_succ,Fin.cons_succ,Fin.cons_succ]
  exact hf ▸ SymmetricPower.tprod_equiv (R := R) (fixFirst e) (Fin.cons x f)

def map (n : ℕ) (x : M) : SymmetricPower R (Fin n) M →ₗ[R] SymmetricPower R (Fin (n+1)) M :=
  SymmetricPowerUniversal.lift (pure n x) (symmetric n x)

theorem map_tprod (n : ℕ) (x : M) (f : Fin n → M) :
    map n x (SymmetricPower.tprod R f) = SymmetricPower.tprod R (Fin.cons x f) :=
  (SymmetricPowerUniversal.lift_tprod (pure n x) (symmetric n x) f).trans (pure_apply n x f)

end CodexAIGC.SymmetricPowerPrepend
