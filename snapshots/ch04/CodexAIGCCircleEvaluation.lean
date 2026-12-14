import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
set_option autoImplicit false

open Metric Set Complex
open scoped Topology Real
attribute [local instance] Classical.propDecidable

namespace CodexAIGC.ComplexAnalysis

private abbrev Circle (R : ℝ) := sphere (0 : ℂ) R

private def kernel {R : ℝ} (a : C(Circle R, ℂ)) (z : ℂ) : ℂ :=
  if hz : z ∈ Circle R then z⁻¹ * a ⟨z, hz⟩ else 0

private theorem kernel_continuousOn {R : ℝ} (hR : 0 < R) (a : C(Circle R, ℂ)) :
    ContinuousOn (kernel a) (Circle R) := by
  rw [continuousOn_iff_continuous_restrict]
  have hne (z : Circle R) : (z : ℂ) ≠ 0 := by
    intro hz
    have he := z.property
    simp [Circle, hz] at he
    exact hR.ne' he.symm
  have hc := (continuous_subtype_val.inv₀ hne).mul a.continuous
  apply hc.congr
  intro z
  change (z : ℂ)⁻¹ * a z = kernel a z
  rw [kernel, dif_pos z.property]

/-- The normalized Cauchy integral at the center is a bounded linear
functional of the function on the boundary circle. -/
def circleEvaluation (R : ℝ) (hR : 0 < R) : C(Circle R, ℂ) →L[ℂ] ℂ := by
  let a0 : ℂ := (2 * (π : ℂ) * I)⁻¹
  let L : C(Circle R, ℂ) →ₗ[ℂ] ℂ := {
    toFun a := a0 • circleIntegral (kernel a) 0 R
    map_add' a b := by
      have hc := circleIntegral.integral_congr (c := 0) hR.le (f := kernel (a + b))
        (g := fun z => kernel a z + kernel b z) (by
          intro z hz
          simp only [kernel, dif_pos hz, ContinuousMap.add_apply, mul_add])
      change a0 • circleIntegral (kernel (a + b)) 0 R = _
      rw [hc, circleIntegral.integral_add
        (ContinuousOn.circleIntegrable hR.le (kernel_continuousOn hR a))
        (ContinuousOn.circleIntegrable hR.le (kernel_continuousOn hR b)), smul_add]
    map_smul' b a := by
      have hc := circleIntegral.integral_congr (c := 0) hR.le (f := kernel (b • a))
        (g := fun z => b • kernel a z) (by
          intro z hz
          simp only [kernel, dif_pos hz, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm])
      change a0 • circleIntegral (kernel (b • a)) 0 R = b • (a0 • circleIntegral (kernel a) 0 R)
      rw [hc, circleIntegral.integral_smul, smul_comm] }
  apply L.mkContinuous 1
  intro a
  have hbound (z : ℂ) (hz : z ∈ Circle R) : ‖kernel a z‖ ≤ R⁻¹ * ‖a‖ := by
    have hz' : ‖z‖ = R := by simpa only [Circle, mem_sphere, dist_zero_right] using hz
    rw [kernel, dif_pos hz, norm_mul, norm_inv, hz']
    exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (inv_nonneg.mpr hR.le)
  have hN := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
  change ‖a0 • circleIntegral (kernel a) 0 R‖ ≤ 1 * ‖a‖
  simpa only [a0, ← mul_assoc, mul_inv_cancel₀ hR.ne'] using hN

theorem circleEvaluation_eq_of_analytic {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (a : C(Circle R, ℂ))
    (ha : ∀ z : Circle R, a z = f z) : circleEvaluation R hR a = f 0 := by
  have h := circleIntegral.integral_congr (c := 0) hR.le (f := kernel a)
    (g := fun z => (z - (0 : ℂ))⁻¹ • f z) (by
      intro z hz
      simp only [kernel, dif_pos hz, sub_zero, smul_eq_mul]
      rw [ha])
  change (2 * (π : ℂ) * I)⁻¹ • circleIntegral (kernel a) 0 R = _
  rw [h]
  exact (hf.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    (mem_ball_self hR)

#print axioms circleEvaluation_eq_of_analytic

end CodexAIGC.ComplexAnalysis
