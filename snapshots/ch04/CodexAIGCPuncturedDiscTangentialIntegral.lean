import CodexAIGCPuncturedDiscChartIntegral
import CodexAIGCPuncturedDiscEulerCommutation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace CodexAIGC.PuncturedDiscEulerOperator

open PuncturedDiscDescent PuncturedDiscEulerSplit AnalyticDirectionalDerivative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ℝ} {P : Set E} {z₀ : ℂ}

/-- In the tangential component of the cone differential, the two
signed sums cancel after applying the normalized Euler integral. -/
theorem tangential_integral_identity {p : ℕ} (hP : IsOpen P) (hr : 0 < r)
    (hz₀ : z₀ ∈ puncturedDisc r)
    (a e n : functions (P ×ˢ puncturedDisc r))
    (hEuler : EqOn (euler a.val) e.val (P ×ˢ puncturedDisc r))
    (g dg : Fin p → functions (P ×ˢ puncturedDisc r))
    (v : Fin p → E) (c : Fin p → E → ℂ) (s : Fin p → ℂ)
    (hc : ∀ j, AnalyticOnNhd ℂ (c j) P)
    (hTangential : ∀ j, EqOn (fun x => c j x.1 * applyAt (g j).val (v j,0) x)
      (dg j).val (P ×ˢ puncturedDisc r))
    (hNormal : n = e - ∑ j : Fin p, s j • dg j) :
    EqOn (fun x => (integral hP hr hz₀ n).val x + ∑ j : Fin p,
      s j * (c j x.1 * applyAt (integral hP hr hz₀ (g j)).val (v j,0) x))
      (fun x => a.val x - a.val (x.1,z₀)) (P ×ˢ puncturedDisc r) := by
  intro x hx
  let I := integral hP hr hz₀
  have hsum (j : Fin p) : (I (dg j)).val x =
      c j x.1 * applyAt (I (g j)).val (v j,0) x :=
    (split_tangent hP hr hz₀ (g j) (dg j) (v j) (hc j) (hTangential j)).2 hx
  have hI : (I n).val x =
      (I e).val x - ∑ j : Fin p, s j * (I (dg j)).val x := by
    rw [hNormal, map_sub, map_sum]
    change (↑(I e - ∑ j : Fin p, I (s j • dg j)) : E × ℂ → ℂ) x =
      (I e).val x - ∑ j : Fin p, s j * (I (dg j)).val x
    simp only [map_smul, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (I n).val x + ∑ j : Fin p, s j * (c j x.1 * applyAt (I (g j)).val (v j,0) x) =
    a.val x - a.val (x.1,z₀)
  simp only [hI, hsum, sub_add_cancel]
  exact (split_euler hP hr hz₀ a e hEuler).2 hx

#print axioms tangential_integral_identity

end CodexAIGC.PuncturedDiscEulerOperator
