import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.Sec02ResidueCoordinateContraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {k q : ℕ}

private theorem tail_injective (k : ℕ) :
    Function.Injective (Fin.natAdd k : Fin q → Fin (k + q)) := by
  intro i j h
  apply Fin.ext
  have hval := congrArg Fin.val h
  change k + i.val = k + j.val at hval
  omega

private theorem addCases_update [DecidableEq (Fin q)] (normal : Fin k → E)
    (e : F →L[ℂ] E) (v : Fin q → F) (i : Fin q) (x : F) :
    Fin.append normal (fun j => e (Function.update v i x j)) =
      Function.update (Fin.append normal (fun j => e (v j))) (Fin.natAdd k i) (e x) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · have ha : Fin.castAdd q a ≠ Fin.natAdd k i := by
      intro h
      have hv := congrArg Fin.val h
      change a.val = k + i.val at hv
      omega
    rw [Fin.append_left, Function.update_of_ne ha, Fin.append_left]
  · by_cases hb : b = i
    · subst b
      simp only [Fin.append_right, Function.update_self]
    · rw [Fin.append_right, Function.update_of_ne hb,
        Function.update_of_ne (fun h => hb (tail_injective k h)), Fin.append_right]

private def contraction (normal : Fin k → E) (e : F →L[ℂ] E)
    (a : E [⋀^Fin (k + q)]→L[ℂ] ℂ) : F [⋀^Fin q]→ₗ[ℂ] ℂ where
  toFun v := a (Fin.append normal (fun j => e (v j)))
  map_update_add' := by
    intro _ v i x y
    simp only [addCases_update, map_add, ContinuousAlternatingMap.map_update_add]
  map_update_smul' := by
    intro _ v i c x
    simp only [addCases_update, map_smul, ContinuousAlternatingMap.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j hij hne
    apply a.map_eq_zero_of_eq _ (i := Fin.natAdd k i) (j := Fin.natAdd k j)
    · simpa only [Fin.append_right] using congrArg e hij
    · exact fun h => hne (tail_injective k h)

/-- Insert the ordered normal vectors first and then the embedded tangent
vectors of the slice. -/
def contract (normal : Fin k → E) (e : F →L[ℂ] E) :
    (E [⋀^Fin (k + q)]→L[ℂ] ℂ) →L[ℂ] (F [⋀^Fin q]→L[ℂ] ℂ) :=
  AlternatingMap.mkContinuousLinear
    { toFun := contraction normal e
      map_add' := by
        intro a b
        ext v
        rfl
      map_smul' := by
        intro c a
        ext v
        rfl }
    ((∏ i, ‖normal i‖) * ‖e‖ ^ q) (by
      intro a v
      change ‖a (Fin.append normal (fun j => e (v j)))‖ ≤ _
      calc
        _ ≤ ‖a‖ * ∏ i : Fin (k + q), ‖(Fin.append normal (fun j => e (v j))) i‖ :=
          a.le_opNorm _
        _ = ‖a‖ * ((∏ i, ‖normal i‖) * ∏ j, ‖e (v j)‖) := by
          rw [Fin.prod_univ_add]
          simp only [Fin.append_left, Fin.append_right]
        _ ≤ ‖a‖ * ((∏ i, ‖normal i‖) * ∏ j, ‖e‖ * ‖v j‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => e.le_opNorm (v j)))
              (Finset.prod_nonneg fun _ _ => norm_nonneg _))
            (norm_nonneg _)
        _ = ((∏ i, ‖normal i‖) * ‖e‖ ^ q) * ‖a‖ * ∏ j, ‖v j‖ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring)

theorem contract_apply (normal : Fin k → E) (e : F →L[ℂ] E)
    (a : E [⋀^Fin (k + q)]→L[ℂ] ℂ) (v : Fin q → F) :
    contract normal e a v = a (Fin.append normal (fun j => e (v j))) := rfl

#print axioms contract

end CodexAIGC.Sec02ResidueCoordinateContraction
