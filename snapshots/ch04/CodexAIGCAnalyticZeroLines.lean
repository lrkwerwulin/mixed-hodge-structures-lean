import CodexAIGCAnalyticFiberZero
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
set_option autoImplicit false

open Filter Metric Set ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonzero analytic germ that vanishes at its center has a nonconstant
restriction to some complex line through the center. -/
theorem exists_line_of_analytic_zero_not_eventually_zero {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hzero : f p = 0) (hn : ¬ ∀ᶠ x in 𝓝 p, f x = 0) :
    ∃ v : E, v ≠ 0 ∧ ¬ ∀ᶠ w : ℂ in 𝓝 0, f (p + w • v) = 0 := by
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ f) p hf
  have hnear : ∃ᶠ x in 𝓝 p, f x ≠ 0 := not_eventually.mp hn
  obtain ⟨b, hb, hbρ⟩ := (hnear.and_eventually (ball_mem_nhds p (half_pos hρ))).exists
  let v := b - p
  have hbp : b ≠ p := fun he => hb (he.symm ▸ hzero)
  have hv : v ≠ 0 := sub_ne_zero.mpr hbp
  refine ⟨v, hv, ?_⟩
  intro hline
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let ℓ : ℂ → E := fun w => p + L w
  have hℓ (w : ℂ) : ℓ w = p + w • v := rfl
  have han : AnalyticOnNhd ℂ (f ∘ ℓ) (ball (0 : ℂ) 2) := by
    intro w hw
    have hw2 : ‖w‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hw
    have hvρ : ‖v‖ < ρ / 2 := by simpa only [v, mem_ball, dist_eq_norm] using hbρ
    have hMul : ‖w‖ * ‖v‖ < ρ := by
      have hL := mul_le_mul_of_nonneg_right hw2.le (norm_nonneg v)
      linarith
    have hℓp : ℓ w ∈ ball p ρ := by
      rw [hℓ, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact hMul
    exact (hBall hℓp).comp (analyticAt_const.add (L.analyticAt w))
  have hEq : Set.EqOn (f ∘ ℓ) (fun _ => 0) (ball (0 : ℂ) 2) :=
    han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self (by norm_num)) hline
  have hOne : (1 : ℂ) ∈ ball (0 : ℂ) 2 := by simp [mem_ball]
  have hℓ1 : ℓ 1 = b := by simp [hℓ, v]
  exact hb (by simpa only [Function.comp_apply, hℓ1] using hEq hOne)

/-- A nonconstant analytic scalar germ near a zero has zeros on all nearby
lines parallel to a suitable complex direction, within any prescribed radius
in the line coordinate. -/
theorem exists_direction_eventually_has_zero {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hzero : f p = 0) (hn : ¬ ∀ᶠ x in 𝓝 p, f x = 0) :
    ∃ v : E, v ≠ 0 ∧ ∀ R : ℝ, 0 < R →
      ∀ᶠ x in 𝓝 p, ∃ w ∈ ball (0 : ℂ) R, f (x + w • v) = 0 := by
  obtain ⟨v, hv, hline⟩ := exists_line_of_analytic_zero_not_eventually_zero hf hzero hn
  refine ⟨v, hv, ?_⟩
  intro R hR
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let M : E × ℂ →L[ℂ] E := (ContinuousLinearMap.fst ℂ E ℂ) +
    L.comp (ContinuousLinearMap.snd ℂ E ℂ)
  have hM : M (p, 0) = p := by simp [M, L]
  have hAt : AnalyticAt ℂ (f ∘ M) (p, 0) := (hM.symm ▸ hf).comp (M.analyticAt (p, 0))
  have hzero' : (f ∘ M) (p, 0) = 0 := by rw [Function.comp_apply, hM, hzero]
  exact eventually_exists_zero_of_analytic_fiber hAt hzero' hline hR

#print axioms exists_line_of_analytic_zero_not_eventually_zero
#print axioms exists_direction_eventually_has_zero

end CodexAIGC.ComplexAnalysis
