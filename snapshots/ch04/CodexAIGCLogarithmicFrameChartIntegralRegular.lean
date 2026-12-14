import CodexAIGCLogarithmicFrameSplitDifferential
import CodexAIGCPuncturedDiscEulerRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicFrameChartIntegral

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameSplitDifferential PuncturedDiscDescent PuncturedDiscEulerOperator RegularEulerPrimitive

variable {d p : ℕ} {r : ℝ} {P Q : Set (E d)} {U V : Set (E (d+1))} {z₀ : ℂ}

set_option maxHeartbeats 900000 in
/-- The coefficientwise normal integral preserves regularity over the
filled disk together with all already filled parameter coordinates. -/
theorem preserves_extension (i : Fin (d+1)) (K : Finset (Fin (d+1)))
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r)
    (hDomFull : ∀ z, z ∈ V ↔ split i z ∈ Q ×ˢ ball (0 : ℂ) r)
    (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ⊆ Q)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U)
    (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U)
    (hInt : ∀ L : Fin p → Fin (d+1), splitCoefficient i K hDom hP b hb L =
      integral hP hr hz₀ (splitCoefficient i K hDom hP a ha (Fin.cons i L)))
    (hReg : ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K a J) g U) :
    ∀ L : Fin p → Fin (d+1), ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K b L) g U := by
  intro L
  let e := split i
  obtain ⟨g,hg,he⟩ := hReg (Fin.cons i L)
  let G := g ∘ e.symm
  have hG : AnalyticOnNhd ℂ G (Q ×ˢ ball (0 : ℂ) r) := by
    intro x hx
    have hxV : e.symm x ∈ V := (hDomFull (e.symm x)).2 (by rwa [e.apply_symm_apply])
    exact (hg _ hxV).comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt x)
  let f := splitCoefficient i K hDom hP a ha (Fin.cons i L)
  have hFg : EqOn f.val G (P ×ˢ puncturedDisc r) := by
    intro x hx
    have hxU : e.symm x ∈ U := (hDom (e.symm x)).2 (by rwa [e.apply_symm_apply])
    exact (splitCoefficient_value i K hDom hP a ha (Fin.cons i L) hx).trans (he hxU)
  obtain ⟨H,hH,hHval⟩ := integral_extends_in_parameters i hQ hP hPQ hr hz₀ f hG hFg
  refine ⟨H ∘ e,?_,?_⟩
  · intro z hz
    exact (hH _ ((hDomFull z).1 hz)).comp (f := e) (e.toContinuousLinearMap.analyticAt z)
  · intro z hz
    have hzP : e z ∈ P ×ˢ puncturedDisc r := (hDom z).1 hz
    have heval := splitCoefficient_value i K hDom hP b hb L hzP
    rw [hInt L, e.symm_apply_apply] at heval
    exact heval.symm.trans (hHval hzP)

#print axioms preserves_extension

end CodexAIGC.LogarithmicFrameChartIntegral
