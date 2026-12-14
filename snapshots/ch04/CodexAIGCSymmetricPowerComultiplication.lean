import CodexAIGCSymmetricPowerUniversal
import CodexAIGCFinDeletionEquiv
import Mathlib.LinearAlgebra.Multilinear.Curry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped TensorProduct BigOperators
namespace CodexAIGC.SymmetricPowerComultiplication
universe u
variable {R : Type} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

def curried (n : ℕ) : M →ₗ[R]
    MultilinearMap R (fun _ : Fin n => M) (SymmetricPower R (Fin n) M ⊗[R] M) where
  toFun x := ((TensorProduct.mk R (SymmetricPower R (Fin n) M) M).flip x).compMultilinearMap
    (SymmetricPower.tprod R)
  map_add' x y := by
    apply MultilinearMap.ext
    intro f
    change SymmetricPower.tprod R f ⊗ₜ[R] (x+y) =
      SymmetricPower.tprod R f ⊗ₜ[R] x + SymmetricPower.tprod R f ⊗ₜ[R] y
    exact TensorProduct.tmul_add _ _ _
  map_smul' r x := by
    apply MultilinearMap.ext
    intro f
    change SymmetricPower.tprod R f ⊗ₜ[R] (r • x) = r • (SymmetricPower.tprod R f ⊗ₜ[R] x)
    simp only [TensorProduct.tmul_smul]

theorem curried_apply (n : ℕ) (x : M) (f : Fin n → M) :
    curried (R := R) n x f = SymmetricPower.tprod R f ⊗ₜ[R] x := rfl

def term {n : ℕ} (i : Fin (n+1)) :
    MultilinearMap R (fun _ : Fin (n+1) => M) (SymmetricPower R (Fin n) M ⊗[R] M) :=
  (curried (R := R) (M := M) n).uncurryLeft.domDomCongr (FinDeletionEquiv.move i)

theorem term_apply {n : ℕ} (i : Fin (n+1)) (f : Fin (n+1) → M) :
    term i f = SymmetricPower.tprod R (fun j => f (i.succAbove j)) ⊗ₜ[R] f i := by
  simp only [term,MultilinearMap.domDomCongr_apply,LinearMap.uncurryLeft_apply,
    curried_apply,FinDeletionEquiv.move_zero]
  have hf : Fin.tail (fun j => f (FinDeletionEquiv.move i j)) =
      (fun j => f (i.succAbove j)) := by
    funext j
    exact congrArg f (FinDeletionEquiv.move_succ i j)
  rw [hf]

theorem term_perm {n : ℕ} (e : Equiv.Perm (Fin (n+1)))
    (i : Fin (n+1)) (f : Fin (n+1) → M) :
    term (R := R) i (fun j => f (e j)) = term (R := R) (e i) f := by
  rw [term_apply,term_apply]
  have hf : (fun j => f (e (i.succAbove j))) =
      (fun j => f ((e i).succAbove (FinDeletionEquiv.remove e i j))) := by
    funext j
    rw [FinDeletionEquiv.remove_spec]
  rw [hf]
  congr 1
  exact SymmetricPower.tprod_equiv (R := R) (FinDeletionEquiv.remove e i)
    (fun j => f ((e i).succAbove j))

def sum (n : ℕ) :
    MultilinearMap R (fun _ : Fin (n+1) => M) (SymmetricPower R (Fin n) M ⊗[R] M) :=
  ∑ i : Fin (n+1),term i

theorem sum_apply (n : ℕ) (f : Fin (n+1) → M) :
    sum n f = ∑ i : Fin (n+1),SymmetricPower.tprod R (fun j => f (i.succAbove j)) ⊗ₜ[R] f i := by
  simp only [sum,MultilinearMap.sum_apply,term_apply]

theorem symmetric (n : ℕ) (e : Equiv.Perm (Fin (n+1))) (f : Fin (n+1) → M) :
    sum (R := R) n (fun i => f (e i)) = sum n f := by
  simp only [sum,MultilinearMap.sum_apply]
  calc
    _ = ∑ i : Fin (n+1),term (R := R) (e i) f := by
      apply Finset.sum_congr rfl
      intro i _
      exact term_perm e i f
    _ = _ := Equiv.sum_comp e (fun i => term (R := R) i f)

def map (n : ℕ) : SymmetricPower R (Fin (n+1)) M →ₗ[R] SymmetricPower R (Fin n) M ⊗[R] M :=
  SymmetricPowerUniversal.lift (sum n) (symmetric n)

theorem map_tprod (n : ℕ) (f : Fin (n+1) → M) :
    map n (SymmetricPower.tprod R f) =
      ∑ i : Fin (n+1),SymmetricPower.tprod R (fun j => f (i.succAbove j)) ⊗ₜ[R] f i := by
  exact (SymmetricPowerUniversal.lift_tprod (sum n) (symmetric n) f).trans (sum_apply n f)

end CodexAIGC.SymmetricPowerComultiplication
