import CodexAIGCAnalyticDiskSectionIntegral
import CodexAIGCLogarithmicCoefficientOperator
import CodexAIGCLogarithmicFrameSplit
import CodexAIGCLogarithmicFrameNormalDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.LogarithmicFrameDiskIntegral

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameContraction LogarithmicCoefficientOperator
  PuncturedDiscEulerOperator RegularEulerPrimitive AnalyticDiskSectionIntegral
  AnalyticDirectionalDerivative

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {a c : ℂ}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ ball a r) (hP : IsOpen P)

include hDom in
private theorem domain_of_split {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    (split i).symm x ∈ U :=
  (hDom _).2 (by rwa [(split i).apply_symm_apply])

/-- The original logarithmic coefficient in a chart with one full disk factor. -/
def splitCoefficient {q : ℕ} (η : E (d+1) → Form (d+1) q) (hη : AnalyticOnNhd ℂ η U)
    (L : Fin q → Fin (d+1)) : functions (P ×ˢ ball a r) :=
  holomorphicSection (hP.prod isOpen_ball) (coefficient K η L ∘ (split i).symm)
    (fun x hx => (coefficient_analytic K (hη _ (domain_of_split i hDom hx)) L).comp
      (f := (split i).symm) ((split i).symm.toContinuousLinearMap.analyticAt x))

theorem splitCoefficient_value {q : ℕ} (η : E (d+1) → Form (d+1) q)
    (hη : AnalyticOnNhd ℂ η U) (L : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    (splitCoefficient i K hDom hP η hη L).val x = coefficient K η L ((split i).symm x) :=
  holomorphicSection_value _ _ _ hx

private theorem contracted_coefficient (hU : IsOpen U) (η : E (d+1) → Form (d+1) (p+1))
    (hη : AnalyticOnNhd ℂ η U) (L : Fin p → Fin (d+1)) :
    changeCoordinates (split i) hDom
        (coefficientSection K hU (contraction K i η) (fun z hz => analytic K i (hη z hz)) L) =
      splitCoefficient i K hDom hP η hη (Fin.cons i L) := by
  apply sections_ext
  intro x hx
  rw [changeCoordinates_value,section_value K hU _ _ L (domain_of_split i hDom hx),
    coefficient_contraction,splitCoefficient_value i K hDom hP _ _ _ hx]

set_option maxHeartbeats 1000000 in
/-- Normal contraction followed by segment integration reconstructs an
actual form on the chart. Its coefficients containing the normal index vanish. -/
theorem integrate (hU : IsOpen U) (hc : c ∈ ball a r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U) :
    ∃ (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U),
      (∀ L : Fin p → Fin (d+1), splitCoefficient i K hDom hP b hb L =
        AnalyticDiskSectionIntegral.integral hP hc (splitCoefficient i K hDom hP η hη (Fin.cons i L))) ∧
      (∀ L : Fin p → Fin (d+1), i ∈ Set.range L →
        EqOn (coefficient K b L) (fun _ => 0) U) := by
  let T := AnalyticDiskSectionIntegral.chartIntegral (split i) hDom hP hc
  obtain ⟨b,hb,hcoef,hVan⟩ := integrate_contraction K i hU hK η hη T
  refine ⟨b,hb,?_,hVan⟩
  intro L
  apply sections_ext
  intro x hx
  let z := (split i).symm x
  have hz : z ∈ U := domain_of_split i hDom hx
  have he : split i z = x := (split i).apply_symm_apply x
  let f := coefficientSection K hU (contraction K i η) (fun w hw => analytic K i (hη w hw)) L
  calc
    (splitCoefficient i K hDom hP b hb L).val x = coefficient K b L z :=
      splitCoefficient_value i K hDom hP b hb L hx
    _ = (T f).val z := hcoef L z hz
    _ = AnalyticCoordinatePrimitive.primitive (changeCoordinates (split i) hDom f).val c (split i z) :=
      AnalyticDiskSectionIntegral.chartIntegral_value (split i) hDom hP hc f hz
    _ = (AnalyticDiskSectionIntegral.integral hP hc
        (splitCoefficient i K hDom hP η hη (Fin.cons i L))).val x := by
      rw [he, contracted_coefficient i K hDom hP hU η hη L,
        AnalyticDiskSectionIntegral.integral_value _ _ _ hx]

set_option maxHeartbeats 1000000 in
/-- On an ordinary coordinate, the normal coefficient of the derivative
of the integrated contraction equals the original normal coefficient. -/
theorem normal_differential (hi : i ∉ K) (hU : IsOpen U) (hc : c ∈ ball a r)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U)
    (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U)
    (hInt : ∀ L, splitCoefficient i K hDom hP b hb L =
      AnalyticDiskSectionIntegral.integral hP hc (splitCoefficient i K hDom hP η hη (Fin.cons i L)))
    (hVan : ∀ L : Fin p → Fin (d+1), i ∈ Set.range L →
      EqOn (coefficient K b L) (fun _ => 0) U)
    (L : Fin p → Fin (d+1)) {z : E (d+1)} (hz : z ∈ U) :
    coefficient K (extDeriv b) (Fin.cons i L) z = coefficient K η (Fin.cons i L) z := by
  let e := split i
  let f := splitCoefficient i K hDom hP η hη (Fin.cons i L)
  let B := AnalyticCoordinatePrimitive.primitive f.val c
  have hez : e z ∈ P ×ˢ ball a r := (hDom z).1 hz
  have hNear : (coefficient K b L ∘ e.symm) =ᶠ[𝓝 (e z)] B := by
    filter_upwards [(hP.prod isOpen_ball).eventually_mem hez] with x hx
    have h := splitCoefficient_value i K hDom hP b hb L hx
    rw [hInt L,AnalyticDiskSectionIntegral.integral_value hP hc _ hx] at h
    exact h.symm
  have hRegular := LogarithmicFrameNormalDerivative.of_vanishing_normal K i hU hz
    (hb z hz).differentiableAt hVan L
  rw [frame_eq_smul,if_neg hi,one_smul] at hRegular
  change coefficient K (extDeriv b) (Fin.cons i L) z =
    applyAt (coefficient K b L) (Pi.single i 1) z at hRegular
  rw [← CoordinateSplitDomain.derivative_normal i
    (coefficient_analytic K (hb z hz) L).differentiableAt] at hRegular
  have hDeriv : applyAt (coefficient K b L ∘ e.symm) (0,1) (e z) =
      applyAt B (0,1) (e z) :=
    congrArg (fun L : E d × ℂ →L[ℂ] ℂ => L (0,1)) hNear.fderiv_eq
  have hB : applyAt B (0,1) (e z) = f.val (e z) :=
    (ParametricEulerDerivative.hasDerivAt_vertical
      ((AnalyticSegmentPrimitive.analyticOnNhd_disk hP f.property.1 hc) (e z) hez).differentiableAt).unique
      (AnalyticSegmentPrimitive.hasDerivAt_disk f.property.1 hez.1 hc hez.2)
  have hf := splitCoefficient_value i K hDom hP η hη (Fin.cons i L) hez
  change f.val (e z) = coefficient K η (Fin.cons i L) (e.symm (e z)) at hf
  rw [e.symm_apply_apply] at hf
  exact hRegular.trans (hDeriv.trans (hB.trans hf))

#print axioms normal_differential

#print axioms integrate

end CodexAIGC.LogarithmicFrameDiskIntegral
