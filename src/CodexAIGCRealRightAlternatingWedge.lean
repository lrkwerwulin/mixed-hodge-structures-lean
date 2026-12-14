import CodexAIGCContinuousAlternatingWedge
import CodexAIGCLastPermutationDecomposition
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
set_option autoImplicit false
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.RealRightAlternatingWedge
open Equiv LastPermutationDecomposition
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sum_snoc (p : ℕ) (a : E [⋀^Fin p]→L[ℝ] ℂ) (l : E →L[ℝ] ℂ)
    (v : Fin p → E) (w : E) (hv : ∀ j, l (v j) = 0) :
    (∑ s : Perm (Fin (p+1)), (Perm.sign s : ℤ) *
      a (fun j => (Fin.snoc v w : Fin (p+1) → E) (s j.castSucc)) *
      l ((Fin.snoc v w : Fin (p+1) → E) (s (Fin.last p)))) =
      (p.factorial : ℂ) * a v * l w := by
  let term (s : Perm (Fin (p+1))) : ℂ := (Perm.sign s : ℤ) *
    a (fun j => (Fin.snoc v w : Fin (p+1) → E) (s j.castSucc)) *
    l ((Fin.snoc v w : Fin (p+1) → E) (s (Fin.last p)))
  have hzero (s : Perm (Fin p)) : term (fromPair p (0,s)) = a v * l w := by
    dsimp only [term]
    rw [snoc_first,zero_last,Fin.snoc_last,LastPermutationDecomposition.sign]
    simp only [ite_true,one_mul]
    have he : ((Perm.sign s : ℤ) : ℂ) * a (v ∘ s) = a v := by
      simpa only [Units.smul_def,zsmul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap]
        using (a.toAlternatingMap.map_congr_perm s (v := v)).symm
    rw [he]
  have hne (k : Fin (p+1)) (s : Perm (Fin p)) (hk : k ≠ 0) :
      term (fromPair p (k,s)) = 0 := by
    have hl : l ((Fin.cons w v : Fin (p+1) → E) k) = 0 := by
      cases k using Fin.cases with
      | zero => exact (hk rfl).elim
      | succ j => simpa only [Fin.cons_succ] using hv j
    dsimp only [term]
    rw [snoc_last,hl,mul_zero]
  change (∑ s, term s) = _
  rw [← (fromPair p).sum_comp term,Fintype.sum_prod_type,Fin.sum_univ_succ]
  have hsucc (k : Fin p) (s : Perm (Fin p)) : term (fromPair p (k.succ,s)) = 0 :=
    hne k.succ s (Fin.succ_ne_zero k)
  simp only [hzero,hsucc,Finset.sum_const_zero,add_zero,
    Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem wedge_snoc (p : ℕ) (a : E [⋀^Fin p]→L[ℝ] ℂ)
    (b : E [⋀^Fin 1]→L[ℝ] ℂ) (l : E →L[ℝ] ℂ)
    (hb : ∀ u : Fin 1 → E, b u = l (u 0))
    (v : Fin p → E) (w : E) (hv : ∀ j, l (v j) = 0)
    (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ)
    (hc : ∀ u, c u = ((p.factorial * (1 : ℕ).factorial : ℕ) : ℂ)⁻¹ *
      ∑ s : Perm (Fin (p+1)), (Perm.sign s : ℤ) *
        a (fun j => u (s (Fin.castAdd 1 j))) * b (fun j => u (s (Fin.natAdd p j)))) :
    c (Fin.snoc v w) = a v * l w := by
  rw [hc]
  simp only [Nat.factorial_one,mul_one,hb]
  have hi (s : Perm (Fin (p+1))) :
      (Fin.snoc v w : Fin (p+1) → E) (s (Fin.natAdd p (0 : Fin 1))) =
        (Fin.snoc v w : Fin (p+1) → E) (s (Fin.last p)) := rfl
  simp only [hi]
  change (p.factorial : ℂ)⁻¹ *
    (∑ s : Perm (Fin (p+1)), (Perm.sign s : ℤ) *
      a (fun j => (Fin.snoc v w : Fin (p+1) → E) (s j.castSucc)) *
      l ((Fin.snoc v w : Fin (p+1) → E) (s (Fin.last p)))) = _
  rw [sum_snoc p a l v w hv]
  have hp : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [← mul_assoc,← mul_assoc,inv_mul_cancel₀ hp,one_mul]

end CodexAIGC.RealRightAlternatingWedge
