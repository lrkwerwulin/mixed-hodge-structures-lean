import CodexAIGCLogarithmicFrameSplitDifferential
import CodexAIGCPuncturedDiscTangentialIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators

namespace CodexAIGC.LogarithmicFrameTangentialResidual

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula RegularEulerPrimitive
  LogarithmicFrameSplitDifferential PuncturedDiscDescent PuncturedDiscEulerOperator
  AnalyticDirectionalDerivative

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {z₀ : ℂ}

set_option maxHeartbeats 1300000 in
/-- On a tangential tuple, subtracting the derivative of the integrated
contraction and the integrated contraction of the derivative leaves
exactly the original coefficient evaluated at the normal base point. -/
theorem coefficient_extends (i : Fin (d+1)) (K : Finset (Fin (d+1))) (hi : i ∈ K)
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r) (hP : IsOpen P)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (a c : E (d+1) → Form (d+1) (p+1)) (b : E (d+1) → Form (d+1) p)
    (ha : AnalyticOnNhd ℂ a U) (hb : AnalyticOnNhd ℂ b U) (hc : AnalyticOnNhd ℂ c U)
    (hbIntegral : ∀ Q : Fin p → Fin (d+1),
      splitCoefficient i K hDom hP b hb Q =
        integral hP hr hz₀ (splitCoefficient i K hDom hP a ha (Fin.cons i Q)))
    (hcIntegral : ∀ Q : Fin (p+1) → Fin (d+1),
      splitCoefficient i K hDom hP c hc Q =
        integral hP hr hz₀ (splitCoefficient i K hDom hP (extDeriv a)
          (exterior_analytic ha) (Fin.cons i Q)))
    (L : Fin (p+1) → Fin d) :
    let J := i.succAbove ∘ L
    ∃ g : E d → ℂ, AnalyticOnNhd ℂ g P ∧
      EqOn (fun z => coefficient K a J z - coefficient K (extDeriv b) J z -
        coefficient K c J z) (fun z => g ((split i z).1)) U ∧
      g = (fun q => (splitCoefficient i K hDom hP a ha J).val (q,z₀)) := by
  let J := i.succAbove ∘ L
  let I := integral hP hr hz₀
  let a' := splitCoefficient i K hDom hP a ha J
  let e := normalDerivativeSection hP a'
  let n := splitCoefficient i K hDom hP (extDeriv a) (exterior_analytic ha) (Fin.cons i J)
  let g (j : Fin (p+1)) := splitCoefficient i K hDom hP a ha (Fin.cons i (j.removeNth J))
  let v (j : Fin (p+1)) := normal (L j)
  let w (j : Fin (p+1)) := weight i K (L j)
  let s (j : Fin (p+1)) : ℂ := (((-1 : ℤ)^j.val : ℤ) : ℂ)
  have hW (j : Fin (p+1)) : AnalyticOnNhd ℂ (w j) P := weight_analytic i K (L j)
  let dg (j : Fin (p+1)) := tangentialDerivativeSection hP (g j) (v j) (hW j)
  have hN : n = e - ∑ j : Fin (p+1), s j • dg j :=
    exterior_normal_section i K hDom hP hi a ha L
  have hB : splitCoefficient i K hDom hP (extDeriv b) (exterior_analytic hb) J =
      ∑ j : Fin (p+1), s j • tangentialDerivativeSection hP (I (g j)) (v j) (hW j) := by
    have h := exterior_tangent_section i K hDom hP b hb L
    dsimp only at h
    simpa only [hbIntegral, J, I, g, v, w, s] using h
  let f (q : E d) := a'.val (q,z₀)
  have hf : AnalyticOnNhd ℂ f P := by
    intro q hq
    have hl : AnalyticAt ℂ (fun q' : E d => (q',z₀)) q := analyticAt_id.prod analyticAt_const
    exact (a'.property.1 (q,z₀) ⟨hq,hz₀⟩).comp (f := fun q' : E d => (q',z₀)) hl
  refine ⟨f,hf,?_,rfl⟩
  intro z hz
  let x := split i z
  have hx : x ∈ P ×ˢ puncturedDisc r := (hDom z).1 hz
  have hCore := tangential_integral_identity hP hr hz₀ a' e n
    (normalDerivativeSection_agrees hP a') g dg v w s hW
    (fun j => tangentialDerivativeSection_agrees hP (g j) (v j) (hW j)) hN hx
  change (I n).val x + ∑ j : Fin (p+1),
    s j * (w j x.1 * applyAt (I (g j)).val (v j,0) x) = a'.val x - f x.1 at hCore
  have hBvalue : coefficient K (extDeriv b) J z = ∑ j : Fin (p+1),
      s j * (w j x.1 * applyAt (I (g j)).val (v j,0) x) := by
    have hEval := splitCoefficient_value i K hDom hP (extDeriv b) (exterior_analytic hb) J hx
    simp only [x, (split i).symm_apply_apply] at hEval
    rw [← hEval, hB]
    change (↑(∑ j : Fin (p+1), s j • tangentialDerivativeSection hP (I (g j)) (v j) (hW j)) :
      E d × ℂ → ℂ) x = _
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← tangentialDerivativeSection_agrees hP (I (g j)) (v j) (hW j) hx]
  have hCvalue : coefficient K c J z = (I n).val x := by
    have hEval := splitCoefficient_value i K hDom hP c hc J hx
    rw [hcIntegral J] at hEval
    simpa only [x, (split i).symm_apply_apply] using hEval.symm
  have hAvalue : a'.val x = coefficient K a J z := by
    simpa only [x, (split i).symm_apply_apply] using splitCoefficient_value i K hDom hP a ha J hx
  rw [← hCvalue, ← hBvalue, hAvalue] at hCore
  change coefficient K a J z - coefficient K (extDeriv b) J z -
    coefficient K c J z = f x.1
  rw [sub_sub, add_comm (coefficient K (extDeriv b) J z) (coefficient K c J z), hCore]
  exact sub_sub_cancel _ _

#print axioms coefficient_extends

end CodexAIGC.LogarithmicFrameTangentialResidual
