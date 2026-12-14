import CodexAIGCComplexAlternatingWedge
import CodexAIGCPermutationInsertion
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
set_option autoImplicit false

open Equiv Equiv.Perm
open scoped BigOperators

namespace CodexAIGC.WedgeDeterminant

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
open ComplexAlternatingWedge

private def signWeight : ℤˣ →* ℂ where
  toFun u := ((u : ℤ) : ℂ)
  map_one' := by simp
  map_mul' u v := by simp

@[simp] private theorem signWeight_neg_one : signWeight (-1) = -1 := by simp [signWeight]

private theorem signWeight_sq (u : ℤˣ) : signWeight u * signWeight u = 1 := by
  rw [← map_mul, ← pow_two, Int.units_sq, map_one]

set_option maxHeartbeats 450000 in
/-- Expansion of a wedge with a one-form by the first argument, with the standard sign. -/
theorem wedge_one {n : ℕ} (a : Alt 1 E) (b : Alt n E) (v : Fin (n+1) → E) :
    wedge a b (fun i => v (i.cast (Nat.add_comm 1 n))) =
      ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
        a (fun _ => v i) * b (i.removeNth v) := by
  let e : Fin (1+n) ≃ Fin (n+1) := finCongr (Nat.add_comm 1 n)
  have e0 (i : Fin 1) : e (Fin.castAdd n i) = 0 := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have es (j : Fin n) : e (Fin.natAdd 1 j) = j.succ := by
    apply Fin.ext
    change 1 + j.val = j.val + 1
    omega
  let F := fun (u : E) (w : Fin n → E) => a (fun _ => u) * b w
  have hsum :
      (∑ s : Perm (Fin (1+n)), signWeight (Perm.sign s) *
        a (fun i => v (e (s (Fin.castAdd n i)))) * b (fun j => v (e (s (Fin.natAdd 1 j))))) =
      ∑ s : Perm (Fin (n+1)), signWeight (Perm.sign s) *
        F (v (s 0)) (fun j => v (s j.succ)) := by
    rw [← Equiv.sum_comp e.permCongr.symm]
    apply Finset.sum_congr rfl
    intro s _
    have he (i : Fin (1+n)) : e (e.permCongr.symm s i) = s (e i) := by
      change e (e.symm (s (e i))) = _
      exact e.apply_symm_apply _
    have hsign : Perm.sign (e.permCongr.symm s) = Perm.sign s :=
      Perm.sign_permCongr e.symm s
    simp only [he, hsign, e0, es, F]
    ring
  rw [wedge_apply]
  simp only [Nat.factorial_one, one_mul]
  change ((n.factorial : ℕ) : ℂ)⁻¹ *
    (∑ s : Perm (Fin (1+n)), signWeight (Perm.sign s) *
      a (fun i => v (e (s (Fin.castAdd n i)))) * b (fun j => v (e (s (Fin.natAdd 1 j))))) = _
  rw [hsum, PermutationInsertion.sum_head signWeight v F, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hterm (s : Perm (Fin n)) :
      signWeight (Perm.sign s) * F (v i) (fun j => i.removeNth v (s j)) =
        F (v i) (i.removeNth v) := by
    have h := b.toAlternatingMap.map_perm (i.removeNth v) s
    change b (fun j => i.removeNth v (s j)) = Perm.sign s • b (i.removeNth v) at h
    have h' : b (fun j => i.removeNth v (s j)) =
        signWeight (Perm.sign s) * b (i.removeNth v) := by
      rw [h, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
      rfl
    simp only [F, h']
    calc
      _ = (signWeight (Perm.sign s) * signWeight (Perm.sign s)) * F (v i) (i.removeNth v) := by
        simp only [F]
        ring
      _ = _ := by rw [signWeight_sq, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, signWeight_neg_one, F]
  have hfac : ((n.factorial : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  calc
    _ = (((n.factorial : ℕ) : ℂ)⁻¹ * (n.factorial : ℂ)) *
          ((-1 : ℂ)^i.val * a (fun _ => v i) * b (i.removeNth v)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hfac, one_mul]

end CodexAIGC.WedgeDeterminant

#print axioms CodexAIGC.WedgeDeterminant.wedge_one