import CodexAIGCContinuousAlternatingWedge
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace CodexAIGC.RealAlternatingRightSwap
open Equiv
variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

abbrev Alt (p : ℕ) (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] :=
  E [⋀^Fin p]→L[ℝ] ℂ

def wedge {p q : ℕ} (a : Alt p E) (b : Alt q E) : Alt (p+q) E :=
  Classical.choose (ContinuousAlternatingWedge.exists_wedge p q a b)

theorem wedge_apply {p q : ℕ} (a : Alt p E) (b : Alt q E) (v : Fin (p+q) → E) :
    wedge a b v = ((p.factorial*q.factorial : ℕ) : ℂ)⁻¹ *
      ∑ s : Perm (Fin (p+q)), (Perm.sign s : ℤ) *
        a (fun i => v (s (Fin.castAdd q i))) * b (fun j => v (s (Fin.natAdd p j))) :=
  Classical.choose_spec (ContinuousAlternatingWedge.exists_wedge p q a b) v

theorem wedge_add_left {p q : ℕ} (a b : Alt p E) (c : Alt q E) :
    wedge (a+b) c = wedge a c + wedge b c := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.add_apply,add_mul,mul_add,
    Finset.sum_add_distrib]

theorem wedge_add_right {p q : ℕ} (a : Alt p E) (b c : Alt q E) :
    wedge a (b+c) = wedge a b + wedge a c := by
  ext v
  simp only [wedge_apply,ContinuousAlternatingMap.add_apply,mul_add,
    Finset.sum_add_distrib]

private theorem right_apply {p : ℕ} (a : Alt p E) (b : Alt 1 E)
    (v : Fin (p+1) → E) :
    wedge a b v = (p.factorial : ℂ)⁻¹ *
      ∑ s : Perm (Fin (p+1)), (Perm.sign s : ℤ) *
        a (fun j => v (s j.castSucc)) * b (fun _ => v (s (Fin.last p))) := by
  rw [wedge_apply]
  simp only [Nat.factorial_one,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  apply congrArg b
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rfl

private def term {p : ℕ} (a : Alt p E) (b c : Alt 1 E)
    (v : Fin (p+1+1) → E) (t : Perm (Fin (p+1))) (s : Perm (Fin (p+1+1))) : ℂ :=
  (Perm.sign s : ℤ) * (Perm.sign t : ℤ) *
    a (fun j => v (s (t j.castSucc).castSucc)) *
    b (fun _ => v (s (t (Fin.last p)).castSucc)) *
    c (fun _ => v (s (Fin.last (p+1))))

private theorem twice {p : ℕ} (a : Alt p E) (b c : Alt 1 E)
    (v : Fin (p+1+1) → E) :
    wedge (wedge a b) c v = ((p+1).factorial : ℂ)⁻¹ * (p.factorial : ℂ)⁻¹ *
      ∑ t : Perm (Fin (p+1)), ∑ s : Perm (Fin (p+1+1)), term a b c v t s := by
  simp only [right_apply]
  rw [Finset.sum_comm]
  simp only [term, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  ring

theorem swap_right {p : ℕ} (a : Alt p E) (b c : Alt 1 E) :
    wedge (wedge a b) c = - wedge (wedge a c) b := by
  ext v
  rw [ContinuousAlternatingMap.neg_apply,twice,twice]
  suffices h : (∑ t : Perm (Fin (p+1)), ∑ s : Perm (Fin (p+1+1)), term a b c v t s) =
      -(∑ t : Perm (Fin (p+1)), ∑ s : Perm (Fin (p+1+1)), term a c b v t s) by
    rw [h]; ring
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  let k : Fin (p+1+1) := (t (Fin.last p)).castSucc
  let l : Fin (p+1+1) := Fin.last (p+1)
  have hkl : k ≠ l := Fin.castSucc_ne_last _
  let r : Perm (Fin (p+1+1)) := Equiv.swap k l
  have hr : Perm.sign r = -1 := Perm.sign_swap hkl
  have hfirst (j : Fin p) : r (t j.castSucc).castSucc = (t j.castSucc).castSucc := by
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have h' : t j.castSucc = t (Fin.last p) := Fin.castSucc_injective _ h
      exact Fin.castSucc_ne_last j (t.injective h')
    · exact Fin.castSucc_ne_last _
  have hk : r k = l := Equiv.swap_apply_left _ _
  have hl : r l = k := Equiv.swap_apply_right _ _
  rw [← Equiv.sum_comp (Equiv.mulRight r) (term a b c v t), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  change term a b c v t (s*r) = - term a c b v t s
  dsimp only [term]
  simp only [Perm.mul_apply,map_mul,hr,
    mul_neg,mul_one,hfirst]
  change _ * _ * _ * b (fun _ => v (s (r k))) * c (fun _ => v (s (r l))) = _
  rw [hk,hl]
  simp only [Units.val_neg,Int.cast_neg]
  dsimp only [k,l]
  ring

end CodexAIGC.RealAlternatingRightSwap

