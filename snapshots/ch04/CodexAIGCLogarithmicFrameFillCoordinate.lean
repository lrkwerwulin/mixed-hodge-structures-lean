import CodexAIGCLogarithmicFrameChartIntegral
import CodexAIGCLogarithmicFrameChartIntegralRegular
import CodexAIGCLogarithmicFrameNormalResidual
import CodexAIGCLogarithmicFrameTangentialResidual
import CodexAIGCLogarithmicFrameTupleExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicFrameFillCoordinate

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameSplitDifferential PuncturedDiscDescent PuncturedDiscEulerOperator RegularEulerPrimitive

variable {d p : ℕ} {r : ℝ} {P Q : Set (E d)} {U U' V : Set (E (d+1))} {z₀ : ℂ}

private theorem parameter_analytic (i : Fin (d+1))
    (hDom : ∀ z, z ∈ V ↔ split i z ∈ P ×ˢ ball (0 : ℂ) r)
    {g : E d → ℂ} (hg : AnalyticOnNhd ℂ g P) :
    AnalyticOnNhd ℂ (fun z => g ((split i z).1)) V := by
  intro z hz
  have hp : (split i z).1 ∈ P := ((hDom z).1 hz).1
  have hm : AnalyticAt ℂ (fun w => (split i w).1) z :=
    analyticAt_fst.comp (f := split i) ((split i).toContinuousLinearMap.analyticAt z)
  exact (hg _ hp).comp (f := fun w => (split i w).1) hm

set_option maxHeartbeats 1500000 in
/-- A closed form modulo regular logarithmic coefficients acquires regular
coefficients across one punctured axis after subtracting an actual exterior derivative. -/
theorem fill (i : Fin (d+1)) (K : Finset (Fin (d+1))) (hi : i ∈ K)
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r)
    (hDomHalf : ∀ z, z ∈ U' ↔ split i z ∈ Q ×ˢ puncturedDisc r)
    (hDomFull : ∀ z, z ∈ V ↔ split i z ∈ Q ×ˢ ball (0 : ℂ) r)
    (hU : IsOpen U) (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : P ⊆ Q)
    (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U)
    (hRegA : ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g U' ∧ EqOn (coefficient K a J) g U)
    (hReg : ∀ J : Fin (p+2) → Fin (d+1), ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K (extDeriv a) J) g U) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
      ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ,
        AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K (fun z => a z - extDeriv b z) J) g U := by
  obtain ⟨b,hb,hbInt,hbVan⟩ :=
    LogarithmicFrameChartIntegral.integrate i K hDom hU hP hr hz₀ hK a ha
  obtain ⟨c,hc,hcInt,hcVan⟩ :=
    LogarithmicFrameChartIntegral.integrate i K hDom hU hP hr hz₀ hK (extDeriv a) (exterior_analytic ha)
  have hcReg := LogarithmicFrameChartIntegral.preserves_extension i K hDom hDomFull hP hQ
    hPQ hr hz₀ (extDeriv a) (exterior_analytic ha) c hc hcInt hReg
  have hRegParam (J : Fin (p+1) → Fin (d+1)) : ∃ G : E d × ℂ → ℂ,
      AnalyticOnNhd ℂ G (Q ×ˢ puncturedDisc r) ∧
        EqOn (splitCoefficient i K hDom hP a ha J).val G (P ×ˢ puncturedDisc r) := by
    obtain ⟨g,hg,he⟩ := hRegA J
    let e := split i
    refine ⟨g ∘ e.symm,?_,?_⟩
    · intro x hx
      have hxU : e.symm x ∈ U' := (hDomHalf _).2 (by rwa [e.apply_symm_apply])
      exact (hg _ hxU).comp (f := e.symm) (e.symm.toContinuousLinearMap.analyticAt x)
    · intro x hx
      have hxU : e.symm x ∈ U := (hDom _).2 (by rwa [e.apply_symm_apply])
      exact (splitCoefficient_value i K hDom hP a ha J hx).trans (he hxU)
  let R (z : E (d+1)) := a z - extDeriv b z - c z
  have hR (J : Fin (p+1) → Fin (d+1)) (z : E (d+1)) :
      coefficient K R J z = coefficient K a J z - coefficient K (extDeriv b) J z - coefficient K c J z := by
    simp only [R, coefficient, ContinuousAlternatingMap.sub_apply]
  have hNormal (L : Fin p → Fin (d+1)) : ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K R (Fin.cons i L)) g U := by
    let f := splitCoefficient i K hDom hP a ha (Fin.cons i L)
    have hA : EqOn (coefficient K a (Fin.cons i L) ∘ (split i).symm) f.val
        (P ×ˢ puncturedDisc r) :=
      fun _ hx => (splitCoefficient_value i K hDom hP a ha (Fin.cons i L) hx).symm
    have hB : EqOn (coefficient K b L ∘ (split i).symm) (integral hP hr hz₀ f).val
        (P ×ˢ puncturedDisc r) := by
      intro x hx
      have he := splitCoefficient_value i K hDom hP b hb L hx
      rw [hbInt L] at he
      exact he.symm
    obtain ⟨g,_,he,hg⟩ := LogarithmicFrameNormalResidual.coefficient_extends i K hi hU hP hDom
      hr hz₀ a b hb hbVan L f hA hB
    obtain ⟨G,hG,hfG⟩ := hRegParam (Fin.cons i L)
    obtain ⟨H,hH,hEq⟩ := constant_extends_in_parameters hP hQ hPQ hr hz₀ f hG hfG
    refine ⟨fun z => H ((split i z).1),parameter_analytic i hDomFull hH,?_⟩
    intro z hz
    have hZero := hcVan (Fin.cons i L) ⟨0,Fin.cons_zero _ _⟩ hz
    change coefficient K c (Fin.cons i L) z = 0 at hZero
    rw [hR, hZero, sub_zero]
    have hp := ((hDom z).1 hz).1
    have hsmall := he hz
    rw [hg] at hsmall
    exact hsmall.trans (hEq hp)
  have hTangent (L : Fin (p+1) → Fin d) : ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g V ∧ EqOn (coefficient K R (i.succAbove ∘ L)) g U := by
    obtain ⟨g,_,he,hg⟩ := LogarithmicFrameTangentialResidual.coefficient_extends i K hi hDom hP
      hr hz₀ a c b ha hb hc hbInt hcInt L
    obtain ⟨G,hG,hfG⟩ := hRegParam (i.succAbove ∘ L)
    have hH : AnalyticOnNhd ℂ (fun q : E d => G (q,z₀)) Q := by
      intro q hq
      have ht : AnalyticAt ℂ (fun y : E d => (y,z₀)) q := analyticAt_id.prod analyticAt_const
      exact (hG (q,z₀) ⟨hq,hz₀⟩).comp (f := fun y : E d => (y,z₀)) ht
    refine ⟨fun z => G ((split i z).1,z₀),parameter_analytic i hDomFull hH,?_⟩
    intro z hz
    rw [hR]
    have hp := ((hDom z).1 hz).1
    have hsmall := he hz
    rw [hg] at hsmall
    exact hsmall.trans (hfG ⟨hp,hz₀⟩)
  have hExt := LogarithmicFrameTupleExtension.extends_coefficients i K R hNormal hTangent
  refine ⟨b,hb,?_⟩
  intro J
  obtain ⟨g,hg,hgVal⟩ := hExt J
  obtain ⟨h,hh,hhVal⟩ := hcReg J
  refine ⟨fun z => g z + h z,fun z hz => (hg z hz).add (hh z hz),?_⟩
  intro z hz
  change coefficient K (fun z => a z - extDeriv b z) J z = g z + h z
  rw [← hgVal hz, ← hhVal hz, hR, sub_add_cancel]
  simp only [coefficient, ContinuousAlternatingMap.sub_apply]

#print axioms fill

end CodexAIGC.LogarithmicFrameFillCoordinate
