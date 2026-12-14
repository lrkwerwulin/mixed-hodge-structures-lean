import CodexAIGCLogarithmicFrameDiskIntegral
import CodexAIGCLogarithmicFrameSplitDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set
open scoped Topology BigOperators

namespace CodexAIGC.LogarithmicFrameDiskDifferential

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  RegularEulerPrimitive AnalyticDirectionalDerivative
open LogarithmicFrameDiskIntegral (splitCoefficient splitCoefficient_value)
open LogarithmicFrameSplitDifferential (weight)

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {a : ℂ}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ ball a r) (hP : IsOpen P)

include hDom in
private theorem mem_source {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    (split i).symm x ∈ U :=
  (hDom _).2 (by rwa [(split i).apply_symm_apply])

private theorem derivative_value {q : ℕ} (η : E (d+1) → Form (d+1) q)
    (hη : AnalyticOnNhd ℂ η U) (L : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) (v : E d × ℂ) :
    applyAt (splitCoefficient i K hDom hP η hη L).val v x =
      applyAt (coefficient K η L ∘ (split i).symm) v x := by
  have he : (splitCoefficient i K hDom hP η hη L).val =ᶠ[𝓝 x]
      (coefficient K η L ∘ (split i).symm) :=
    ((hP.prod isOpen_ball).eventually_mem hx).mono
      (fun _ hy => splitCoefficient_value i K hDom hP η hη L hy)
  exact congrArg (fun D : E d × ℂ →L[ℂ] ℂ => D v) he.fderiv_eq

/-- The frame derivative in an ordinary coordinate is an unweighted
vertical derivative of the actual split coefficient. -/
theorem normal_value (hi : i ∉ K) {q : ℕ} (η : E (d+1) → Form (d+1) q)
    (hη : AnalyticOnNhd ℂ η U) (L : Fin q → Fin (d+1))
    {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    applyAt (splitCoefficient i K hDom hP η hη L).val (0,1) x =
      fderiv ℂ (coefficient K η L) ((split i).symm x) (frame K i ((split i).symm x)) := by
  rw [derivative_value i K hDom hP η hη L hx,frame_eq_smul,if_neg hi,one_smul]
  have h := CoordinateSplitDomain.derivative_normal i
    (coefficient_analytic K (hη _ (mem_source i hDom hx)) L).differentiableAt
  simpa only [(split i).apply_symm_apply, applyAt, normal] using h

/-- The other frame derivatives keep the same multiplier, which depends
only on the parameters of the split chart. -/
theorem tangent_value {q : ℕ} (η : E (d+1) → Form (d+1) q)
    (hη : AnalyticOnNhd ℂ η U) (L : Fin q → Fin (d+1)) (j : Fin d)
    {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    weight i K j x.1 * applyAt (splitCoefficient i K hDom hP η hη L).val (normal j,0) x =
      fderiv ℂ (coefficient K η L) ((split i).symm x) (frame K (i.succAbove j) ((split i).symm x)) := by
  rw [derivative_value i K hDom hP η hη L hx]
  have h := LogarithmicFrameSplit.derivative_tangent i K
    (coefficient_analytic K (hη _ (mem_source i hDom hx)) L).differentiableAt j
  simpa only [(split i).apply_symm_apply,weight,normal] using h

set_option maxHeartbeats 950000 in
theorem exterior_tangent (b : E (d+1) → Form (d+1) p) (hb : AnalyticOnNhd ℂ b U)
    (L : Fin (p+1) → Fin d) {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    let J := i.succAbove ∘ L
    coefficient K (extDeriv b) J ((split i).symm x) =
      ∑ j : Fin (p+1), (((-1 : ℤ)^j.val : ℤ) : ℂ) *
        (weight i K (L j) x.1 *
          applyAt (splitCoefficient i K hDom hP b hb (j.removeNth J)).val (normal (L j),0) x) := by
  dsimp only
  have h := exterior_coefficient (d := d+1) (p := p) K (ω := b)
    (hb _ (mem_source i hDom hx)).differentiableAt (i.succAbove ∘ L)
  change coefficient K (extDeriv b) (i.succAbove ∘ L) ((split i).symm x) =
    ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
      fderiv ℂ (coefficient K b (j.removeNth (i.succAbove ∘ L))) ((split i).symm x)
        (frame K (i.succAbove (L j)) ((split i).symm x)) at h
  simpa only [← tangent_value i K hDom hP b hb _ _ hx,← smul_eq_mul,Int.cast_smul_eq_zsmul] using h

set_option maxHeartbeats 950000 in
/-- Closedness expresses the vertical derivative of a tangent coefficient
as the signed sum of the original tangent derivatives of normal coefficients. -/
theorem closed_vertical (hi : i ∉ K)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U)
    (hClosed : EqOn (extDeriv η) 0 U) (L : Fin (p+1) → Fin d)
    {x : E d × ℂ} (hx : x ∈ P ×ˢ ball a r) :
    let J := i.succAbove ∘ L
    applyAt (splitCoefficient i K hDom hP η hη J).val (0,1) x =
      ∑ j : Fin (p+1), (((-1 : ℤ)^j.val : ℤ) : ℂ) *
        (weight i K (L j) x.1 *
          applyAt (splitCoefficient i K hDom hP η hη (Fin.cons i (j.removeNth J))).val
            (normal (L j),0) x) := by
  let J := i.succAbove ∘ L
  let z := (split i).symm x
  have hz := mem_source i hDom hx
  have h := exterior_cons K (hη z hz).differentiableAt i J
  have hZero : coefficient K (extDeriv η) (Fin.cons i J) z = 0 := by
    unfold coefficient
    rw [hClosed hz]
    rfl
  rw [hZero] at h
  have h' := sub_eq_zero.mp h.symm
  change fderiv ℂ (coefficient K η J) z (frame K i z) =
    ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
      fderiv ℂ (coefficient K η (Fin.cons i (j.removeNth J))) z (frame K (i.succAbove (L j)) z) at h'
  simpa only [z,J,← normal_value i K hDom hP hi η hη _ hx,
    ← tangent_value i K hDom hP η hη _ _ hx,← smul_eq_mul,Int.cast_smul_eq_zsmul] using h'

#print axioms normal_value
#print axioms tangent_value
#print axioms exterior_tangent
#print axioms closed_vertical

end CodexAIGC.LogarithmicFrameDiskDifferential