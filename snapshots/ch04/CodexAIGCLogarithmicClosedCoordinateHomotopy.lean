import CodexAIGCLogarithmicFrameChartIntegral
import CodexAIGCLogarithmicFrameNormalResidual
import CodexAIGCLogarithmicFrameTangentialResidual
import CodexAIGCLogarithmicPrimitiveDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.LogarithmicClosedCoordinateHomotopy

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameSplitDifferential PuncturedDiscDescent PuncturedDiscEulerOperator
  RegularEulerPrimitive

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {z₀ : ℂ}

private theorem split_coefficient_eq_zero {k : ℕ}
    (i : Fin (d+1)) (K : Finset (Fin (d+1)))
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r) (hP : IsOpen P)
    (a : E (d+1) → Form (d+1) k) (ha : AnalyticOnNhd ℂ a U)
    (hZero : EqOn a 0 U) (J : Fin k → Fin (d+1)) :
    splitCoefficient i K hDom hP a ha J = 0 := by
  apply sections_ext
  intro x hx
  have hz : (split i).symm x ∈ U :=
    (hDom _).2 (by rwa [(split i).apply_symm_apply])
  rw [splitCoefficient_value i K hDom hP a ha J hx]
  change a ((split i).symm x) (fun j => frame K (J j) ((split i).symm x)) = 0
  rw [hZero hz]
  rfl

set_option maxHeartbeats 1500000 in
/-- Subtract an actual coboundary from a closed holomorphic form on the
punctured chart. Normal coefficients become Euler constants. Tangential
coefficients become the value on the fixed normal slice. -/
theorem normalize (i : Fin (d+1)) (K : Finset (Fin (d+1))) (hi : i ∈ K)
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r)
    (hU : IsOpen U) (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U)
    (hClosed : EqOn (extDeriv a) 0 U) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
      let R (z : E (d+1)) := a z - extDeriv b z
      EqOn (extDeriv R) 0 U ∧
      (∀ L : Fin p → Fin (d+1),
        EqOn (coefficient K R (Fin.cons i L)) (fun z =>
          (split hP hr hz₀ (splitCoefficient i K hDom hP a ha (Fin.cons i L))).1.val
            ((split i z).1)) U) ∧
      (∀ L : Fin (p+1) → Fin d,
        EqOn (coefficient K R (i.succAbove ∘ L)) (fun z =>
          (splitCoefficient i K hDom hP a ha (i.succAbove ∘ L)).val ((split i z).1,z₀)) U) := by
  obtain ⟨b,hb,hbInt,hbVan⟩ :=
    LogarithmicFrameChartIntegral.integrate i K hDom hU hP hr hz₀ hK a ha
  refine ⟨b,hb,?_,?_,?_⟩
  · intro z hz
    exact (LogarithmicPrimitiveDerivative.derivative_subtract (ha z hz) (hb z hz)).trans (hClosed hz)
  · intro L
    let f := splitCoefficient i K hDom hP a ha (Fin.cons i L)
    have hA : EqOn (coefficient K a (Fin.cons i L) ∘ (split i).symm) f.val
        (P ×ˢ puncturedDisc r) :=
      fun _ hx => (splitCoefficient_value i K hDom hP a ha (Fin.cons i L) hx).symm
    have hB : EqOn (coefficient K b L ∘ (split i).symm) (integral hP hr hz₀ f).val
        (P ×ˢ puncturedDisc r) := by
      intro x hx
      have hv := splitCoefficient_value i K hDom hP b hb L hx
      rw [hbInt L] at hv
      exact hv.symm
    obtain ⟨g,_,he,hg⟩ :=
      LogarithmicFrameNormalResidual.coefficient_extends i K hi hU hP hDom
        hr hz₀ a b hb hbVan L f hA hB
    intro z hz
    have h := he hz
    rw [hg] at h
    simpa only [coefficient, ContinuousAlternatingMap.sub_apply] using h
  · let c : E (d+1) → Form (d+1) (p+1) := 0
    have hc : AnalyticOnNhd ℂ c U := fun _ _ => analyticAt_const
    have hcInt (L : Fin (p+1) → Fin (d+1)) :
        splitCoefficient i K hDom hP c hc L =
          integral hP hr hz₀ (splitCoefficient i K hDom hP (extDeriv a)
            (exterior_analytic ha) (Fin.cons i L)) := by
      rw [split_coefficient_eq_zero i K hDom hP c hc (fun _ _ => rfl) L,
        split_coefficient_eq_zero i K hDom hP _ (exterior_analytic ha) hClosed, map_zero]
    intro L
    obtain ⟨g,_,he,hg⟩ :=
      LogarithmicFrameTangentialResidual.coefficient_extends i K hi hDom hP
        hr hz₀ a c b ha hb hc hbInt hcInt L
    intro z hz
    have h := he hz
    change coefficient K a (i.succAbove ∘ L) z -
      coefficient K (extDeriv b) (i.succAbove ∘ L) z - coefficient K c (i.succAbove ∘ L) z =
        g ((split i z).1) at h
    have hcZero : coefficient K c (i.succAbove ∘ L) z = 0 := rfl
    rw [hcZero, sub_zero, hg] at h
    simpa only [coefficient, ContinuousAlternatingMap.sub_apply] using h

#print axioms normalize

end CodexAIGC.LogarithmicClosedCoordinateHomotopy
