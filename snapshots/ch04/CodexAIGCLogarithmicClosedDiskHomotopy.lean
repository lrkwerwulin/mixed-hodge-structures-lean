import CodexAIGCLogarithmicFrameDiskDifferential
import CodexAIGCAnalyticSegmentPrimitiveCommutation
import CodexAIGCLogarithmicPrimitiveDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped BigOperators Topology

namespace CodexAIGC.LogarithmicClosedDiskHomotopy

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  RegularEulerPrimitive AnalyticDirectionalDerivative
open LogarithmicFrameDiskIntegral (splitCoefficient splitCoefficient_value)
open LogarithmicFrameSplitDifferential (weight)
open AnalyticCoordinatePrimitive (primitive)
open AnalyticSegmentPrimitive

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {a c : ℂ}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ ball a r) (hP : IsOpen P)

set_option maxHeartbeats 2000000 in
/-- Subtracting the derivative of the normal integral restricts every
tangential coefficient of a closed form to the chosen normal slice. -/
theorem tangent_frozen (hi : i ∉ K) (hc : c ∈ ball a r)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U)
    (hClosed : EqOn (extDeriv η) 0 U)
    (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U)
    (hInt : ∀ L, splitCoefficient i K hDom hP b hb L =
      AnalyticDiskSectionIntegral.integral hP hc
        (splitCoefficient i K hDom hP η hη (Fin.cons i L)))
    (L : Fin (p+1) → Fin d) {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    let J := i.succAbove ∘ L
    coefficient K (fun z => η z - extDeriv b z) J ((split i).symm x) =
      (splitCoefficient i K hDom hP η hη J).val (x.1,c) := by
  obtain ⟨q,t⟩ := x
  let J := i.succAbove ∘ L
  let u := splitCoefficient i K hDom hP η hη J
  let f (j : Fin (p+1)) := splitCoefficient i K hDom hP η hη (Fin.cons i (j.removeNth J))
  let g (j : Fin (p+1)) := applyAt (f j).val (normal (L j),0)
  let s (j : Fin (p+1)) : ℂ := (((-1 : ℤ)^j.val : ℤ) : ℂ) * weight i K (L j) q
  let R (z : ℂ) := u.val (q,z) - ∑ j, s j * primitive (g j) c (q,z)
  have hq : q ∈ P := hx.1
  have ht : t ∈ ball a r := hx.2
  have hg (j : Fin (p+1)) : AnalyticOnNhd ℂ (g j) (P ×ˢ ball a r) :=
    fun w hw => AnalyticDirectionalDerivative.analyticAt ((f j).property.1 w hw) (normal (L j),0)
  have hD (z : ℂ) (hz : z ∈ ball a r) : HasDerivAt R 0 z := by
    have hLeft := ParametricEulerDerivative.hasDerivAt_vertical
      (u.property.1 (q,z) ⟨hq,hz⟩).differentiableAt
    have hRight (j : Fin (p+1)) :
        HasDerivAt (fun w => s j * primitive (g j) c (q,w)) (s j * g j (q,z)) z :=
      (hasDerivAt_disk (hg j) hq hc hz).const_mul (s j)
    have h := hLeft.fun_sub (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hRight j))
    change HasDerivAt R (applyAt u.val (0,1) (q,z) - ∑ j, s j * g j (q,z)) z at h
    have he := LogarithmicFrameDiskDifferential.closed_vertical i K hDom hP hi η hη hClosed L
      (x := (q,z)) ⟨hq,hz⟩
    have hSum : applyAt u.val (0,1) (q,z) = ∑ j, s j * g j (q,z) := by
      simpa only [u,J,f,g,s,mul_assoc] using he
    rwa [hSum,sub_self] at h
  have hConst : R t = R c := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hD z hz).deriv) ht hc
  have hBase : R c = u.val (q,c) := by
    simp [R,primitive]
  have hDerivCoeff (j : Fin (p+1)) :
      applyAt (splitCoefficient i K hDom hP b hb (j.removeNth J)).val (normal (L j),0) (q,t) =
        primitive (g j) c (q,t) := by
    have he : (splitCoefficient i K hDom hP b hb (j.removeNth J)).val =ᶠ[𝓝 (q,t)]
        primitive (f j).val c := by
      filter_upwards [(hP.prod isOpen_ball).eventually_mem hx] with w hw
      rw [hInt (j.removeNth J),AnalyticDiskSectionIntegral.integral_value hP hc _ hw]
    have h := congrArg (fun D : E d × ℂ →L[ℂ] ℂ => D (normal (L j),0)) he.fderiv_eq
    exact h.trans (tangent_commutes hP (f j).property.1 hc hq ht (normal (L j)))
  have hB : coefficient K (extDeriv b) J ((split i).symm (q,t)) =
      ∑ j, s j * primitive (g j) c (q,t) := by
    have h := LogarithmicFrameDiskDifferential.exterior_tangent i K hDom hP b hb L (x := (q,t)) hx
    change coefficient K (extDeriv b) J ((split i).symm (q,t)) =
      ∑ j : Fin (p+1), (((-1 : ℤ)^j.val : ℤ) : ℂ) *
        (weight i K (L j) q *
          applyAt (splitCoefficient i K hDom hP b hb (j.removeNth J)).val (normal (L j),0) (q,t)) at h
    simpa only [hDerivCoeff,s,mul_assoc] using h
  have hu := splitCoefficient_value i K hDom hP η hη J (x := (q,t)) hx
  change coefficient K (fun z => η z - extDeriv b z) J ((split i).symm (q,t)) = u.val (q,c)
  calc
    _ = coefficient K η J ((split i).symm (q,t)) -
        coefficient K (extDeriv b) J ((split i).symm (q,t)) := by
      simp only [coefficient,ContinuousAlternatingMap.sub_apply]
    _ = R t := by rw [← hu,hB]
    _ = R c := hConst
    _ = u.val (q,c) := hBase

/-- Eliminate a whole ordinary disk coordinate from the cohomology
representative while keeping the primitive on the original chart. -/
theorem normalize (hi : i ∉ K) (hU : IsOpen U) (hc : c ∈ ball a r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U)
    (hClosed : EqOn (extDeriv η) 0 U) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
      let R (z : E (d+1)) := η z - extDeriv b z
      EqOn (extDeriv R) 0 U ∧
      (∀ L : Fin p → Fin (d+1), EqOn (coefficient K R (Fin.cons i L)) (fun _ => 0) U) ∧
      (∀ L : Fin (p+1) → Fin d,
        EqOn (coefficient K R (i.succAbove ∘ L)) (fun z =>
          (splitCoefficient i K hDom hP η hη (i.succAbove ∘ L)).val ((split i z).1,c)) U) := by
  obtain ⟨b,hb,hInt,hVan⟩ := LogarithmicFrameDiskIntegral.integrate i K hDom hP hU hc hK η hη
  refine ⟨b,hb,?_,?_,?_⟩
  · intro z hz
    exact (LogarithmicPrimitiveDerivative.derivative_subtract (hη z hz) (hb z hz)).trans (hClosed hz)
  · intro L z hz
    have he := LogarithmicFrameDiskIntegral.normal_differential i K hDom hP
      hi hU hc η hη b hb hInt hVan L hz
    have hSub : coefficient K (fun w => η w - extDeriv b w) (Fin.cons i L) z =
        coefficient K η (Fin.cons i L) z - coefficient K (extDeriv b) (Fin.cons i L) z := by
      simp only [coefficient,ContinuousAlternatingMap.sub_apply]
    rw [hSub,he,sub_self]
  · intro L z hz
    have h := tangent_frozen i K hDom hP hi hc η hη hClosed b hb hInt L (x := split i z) ((hDom z).1 hz)
    simpa only [(split i).symm_apply_apply] using h

#print axioms normalize

#print axioms tangent_frozen

end CodexAIGC.LogarithmicClosedDiskHomotopy