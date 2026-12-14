import CodexAIGCLogarithmicCoefficientOperator
import CodexAIGCLogarithmicFrameSplitDifferential
import CodexAIGCPuncturedDiscChartIntegral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.LogarithmicFrameChartIntegral

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameContraction LogarithmicCoefficientOperator LogarithmicFrameSplitDifferential
  PuncturedDiscDescent PuncturedDiscEulerOperator RegularEulerPrimitive

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {z₀ : ℂ}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r) (hU : IsOpen U) (hP : IsOpen P)

private theorem contracted_coefficient (a : E (d+1) → Form (d+1) (p+1))
    (ha : AnalyticOnNhd ℂ a U) (L : Fin p → Fin (d+1)) :
    changeCoordinates (split i) hDom
        (coefficientSection K hU (contraction K i a) (fun z hz => analytic K i (ha z hz)) L) =
      splitCoefficient i K hDom hP a ha (Fin.cons i L) := by
  apply sections_ext
  intro x hx
  have hz : (split i).symm x ∈ U :=
    (hDom _).2 (by rwa [(split i).apply_symm_apply])
  rw [changeCoordinates_value, section_value K hU _ _ L hz,
    coefficient_contraction, splitCoefficient_value i K hDom hP _ _ _ hx]

include hU in
set_option maxHeartbeats 950000 in
/-- The holomorphic coefficient integrals reconstruct a genuine
punctured form. Its coefficients involving the integrated direction vanish. -/
theorem integrate (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U) :
    ∃ (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U),
      (∀ L : Fin p → Fin (d+1), splitCoefficient i K hDom hP b hb L =
        integral hP hr hz₀ (splitCoefficient i K hDom hP a ha (Fin.cons i L))) ∧
      (∀ L : Fin p → Fin (d+1), i ∈ Set.range L →
        EqOn (coefficient K b L) (fun _ => 0) U) := by
  let T := chartIntegral (split i) hDom hP hr hz₀
  obtain ⟨b,hb,hcoef,hVan⟩ := integrate_contraction K i hU hK a ha T
  refine ⟨b,hb,?_,hVan⟩
  intro L
  apply sections_ext
  intro x hx
  let z := (split i).symm x
  have hz : z ∈ U := (hDom z).2 (by simpa only [z, (split i).apply_symm_apply] using hx)
  have hzx : split i z = x := (split i).apply_symm_apply x
  let f := coefficientSection K hU (contraction K i a) (fun w hw => analytic K i (ha w hw)) L
  calc
    (splitCoefficient i K hDom hP b hb L).val x = coefficient K b L z :=
      splitCoefficient_value i K hDom hP b hb L hx
    _ = (T f).val z := hcoef L z hz
    _ = (integral hP hr hz₀ (changeCoordinates (split i) hDom f)).val (split i z) :=
      chartIntegral_value (split i) hDom hP hr hz₀ f z
    _ = (integral hP hr hz₀ (splitCoefficient i K hDom hP a ha (Fin.cons i L))).val x := by
      rw [hzx, contracted_coefficient i K hDom hU hP a ha L]

#print axioms integrate

end CodexAIGC.LogarithmicFrameChartIntegral
