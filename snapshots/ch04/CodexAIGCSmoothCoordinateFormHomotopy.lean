import CodexAIGCSmoothCoordinateFormPullback
import CodexAIGCSmoothPathFormHomotopy

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ContDiff Interval

namespace CodexAIGC.SmoothCoordinateFormHomotopy

open SmoothCoordinateFormPullback SmoothPathFormHomotopy
open ConstantVectorFormContraction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {p : ℕ}

private theorem pull_slice {H : ℝ × E → E} (a : E → E [⋀^Fin p]→L[ℝ] ℂ)
    {t : ℝ} {x : E} (hH : DifferentiableAt ℝ H (t,x)) :
    spatial p (pull H a (t,x)) = pull (fun y => H (t,y)) a x := by
  have hk : HasFDerivAt (fun y : E => (t,y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    hasFDerivAt_prodMk_right t x
  have hD : fderiv ℝ (fun y => H (t,y)) x =
      (fderiv ℝ H (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    (hH.hasFDerivAt.comp x hk).fderiv
  change _ = (a (H (t,x))).compContinuousLinearMap (fderiv ℝ (fun y => H (t,y)) x)
  rw [hD]
  ext v
  rfl

/-- Pullbacks of a closed form along the endpoints of an actual smooth
deformation differ by the exterior derivative of the integrated contraction. -/
theorem closed_path {U : Set E} (hU : IsOpen U) {H : ℝ × E → E}
    (hH : ContDiff ℝ ∞ H) (hMaps : MapsTo H (Icc (0 : ℝ) 1 ×ˢ U) U)
    {a : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ}
    (ha : ContDiffOn ℝ ∞ a U) (hClosed : EqOn (extDeriv a) 0 U) :
    ContDiffOn ℝ ∞ (primitive (pull H a)) U ∧
      EqOn (extDeriv (primitive (pull H a)))
        (pull (fun y => H (1,y)) a - pull (fun y => H (0,y)) a) U := by
  let Ω := H ⁻¹' U
  have hΩ : IsOpen Ω := hU.preimage hH.continuous
  have hH2 : ContDiff ℝ 2 H := hH.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hs,he⟩ := closed_homotopy hU hΩ hMaps (pull H a)
    (smooth hH (fun _ hz => hz) ha)
    (closed hU hH2 (fun _ hz => hz) ha hClosed)
  refine ⟨hs,?_⟩
  intro x hx
  have h := he hx
  change extDeriv (primitive (pull H a)) x =
    spatial (p+1) (pull H a (1,x)) - spatial (p+1) (pull H a (0,x)) at h
  simpa only [pull_slice a (hH.differentiable (by simp) (1,x)),
    pull_slice a (hH.differentiable (by simp) (0,x)), Pi.sub_apply] using h

/-- A deformation equivariant for a translation preserves the periodicity of
the explicit primitive. -/
theorem primitive_periodic {U : Set E} {H : ℝ × E → E} (v : E)
    (hMaps : MapsTo H (Icc (0 : ℝ) 1 ×ˢ U) U)
    (hEq : ∀ z, H (z+(0,v)) = H z + v)
    (a : E → E [⋀^Fin (p+1)]→L[ℝ] ℂ)
    (hPer : ∀ x ∈ U, a (x+v) = a x) {x : E} (hx : x ∈ U) :
    primitive (pull H a) (x+v) = primitive (pull H a) x := by
  have hD (z : ℝ × E) : fderiv ℝ H (z+(0,v)) = fderiv ℝ H z := by
    rw [← fderiv_comp_add_right]
    change fderiv ℝ (fun y => H (y+(0,v))) z = _
    simp only [hEq, fderiv_add_const]
  apply intervalIntegral.integral_congr
  intro t ht
  have h01 : t ∈ Icc (0 : ℝ) 1 :=
    (uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)) ▸ ht
  have hMem : H (t,x) ∈ U := hMaps ⟨h01,hx⟩
  have hShift : pull H a (t,x+v) = pull H a (t,x) := by
    have hPair : (t,x+v) = (t,x) + (0,v) := by
      apply Prod.ext <;> simp
    rw [hPair]
    simp only [pull,hD,hEq,hPer _ hMem]
  change spatial p (contraction (1,0) (pull H a (t,x+v))) =
    spatial p (contraction (1,0) (pull H a (t,x)))
  rw [hShift]

#print axioms closed_path
#print axioms primitive_periodic

end CodexAIGC.SmoothCoordinateFormHomotopy
