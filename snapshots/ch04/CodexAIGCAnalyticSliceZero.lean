import Mathlib.Analysis.Complex.OpenMapping

noncomputable section
set_option autoImplicit false

open Set Filter Metric
open scoped Topology

namespace CodexAIGC.AnalyticSliceZero

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An isolated zero along a complex line persists on nearby parallel lines.
The zero remains in the supplied open set. -/
theorem eventually_exists {f : E → ℂ} {U : Set E} {x v : E}
    (hU : IsOpen U) (hx : x ∈ U) (hf : AnalyticOnNhd ℂ f U) (hzero : f x = 0)
    (hpunctured : ∀ᶠ t : ℂ in 𝓝[≠] 0, f (x + t • v) ≠ 0) :
    ∀ᶠ w in 𝓝 x, ∃ t : ℂ, w + t • v ∈ U ∧ f (w + t • v) = 0 := by
  let L (w : E) (t : ℂ) := w + t • v
  let F (w : E) (t : ℂ) := f (L w t)
  have hL : Continuous (fun z : E × ℂ => L z.1 z.2) := by
    dsimp only [L]
    fun_prop
  have hline : Continuous (L x) := by
    dsimp only [L]
    fun_prop
  have hzero' : F x 0 = 0 := by simpa [F, L] using hzero
  have hUevent : ∀ᶠ t : ℂ in 𝓝 0, L x t ∈ U :=
    hline.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa [L] using hx))
  obtain ⟨R, hR, hdata⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hUevent.and (eventually_nhdsWithin_iff.mp hpunctured))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hdomain : ∀ᶠ w in 𝓝 x, ∀ t ∈ closedBall (0 : ℂ) R, L w t ∈ U := by
    apply (isCompact_closedBall (0 : ℂ) R).eventually_forall_of_forall_eventually
    intro t ht
    exact hL.continuousAt.preimage_mem_nhds (hU.mem_nhds (hdata ht).1)
  have hsphere : (sphere (0 : ℂ) r).Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  have hsphereR : sphere (0 : ℂ) r ⊆ ball 0 R :=
    fun _ ht => mem_ball.mpr ((mem_sphere.mp ht).trans_lt hrR)
  have hcont : ContinuousOn (fun t => ‖F x t‖) (sphere (0 : ℂ) r) := by
    intro t ht
    exact (((hf _ (hdata (ball_subset_closedBall (hsphereR ht))).1).continuousAt.comp
      hline.continuousAt).norm).continuousWithinAt
  obtain ⟨s, hs, hmin⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMinOn hsphere hcont
  have hsne : s ≠ 0 := ne_of_mem_sphere hs hr.ne.symm
  let δ := ‖F x s‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr
    ((hdata (ball_subset_closedBall (hsphereR hs))).2 hsne))
  have hbound : ∀ᶠ w in 𝓝 x, ∀ t ∈ sphere (0 : ℂ) r, δ < ‖F w t‖ := by
    apply (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually
    intro t ht
    have hc₀ : ContinuousAt (fun z : E × ℂ => F z.1 z.2) (x,t) :=
      ContinuousAt.comp (f := fun z : E × ℂ => L z.1 z.2) (x := (x,t))
        (hf (L x t) (hdata (ball_subset_closedBall (hsphereR ht))).1).continuousAt hL.continuousAt
    have hlt : δ < ‖F x t‖ := by
      exact (half_lt_self (show 0 < ‖F x s‖ by dsimp [δ] at hδ; linarith)).trans_le (hmin ht)
    exact hc₀.norm.preimage_mem_nhds (Ioi_mem_nhds hlt)
  have hcenter : ∀ᶠ w in 𝓝 x, ‖F w 0‖ < δ / 4 := by
    have hcont₀ : ContinuousAt (fun w => ‖F w 0‖) x := by
      simpa only [F, L, zero_smul, add_zero] using (hf x hx).continuousAt.norm
    have hlt : ‖F x 0‖ < δ / 4 := by rw [hzero', norm_zero]; positivity
    exact hcont₀.preimage_mem_nhds (Iio_mem_nhds hlt)
  filter_upwards [hdomain, hbound, hcenter] with w hw hwb hwc
  have ha : AnalyticOnNhd ℂ (F w) (ball 0 R) := by
    intro t ht
    have h : AnalyticAt ℂ (L w) t := by
      dsimp only [L]
      fun_prop
    exact (hf _ (hw t (ball_subset_closedBall ht))).comp h
  have hclosed : AnalyticOnNhd ℂ (F w) (closedBall 0 r) :=
    ha.mono (closedBall_subset_ball hrR)
  have hdiff : DiffContOnCl ℂ (F w) (ball 0 r) :=
    ⟨hclosed.differentiableOn.mono ball_subset_closedBall,
      (closure_ball (0 : ℂ) hr.ne.symm).symm ▸ hclosed.continuousOn⟩
  have hnonconstant : ∃ᶠ t in 𝓝 (0 : ℂ), F w t ≠ F w 0 := by
    rw [Filter.Frequently]
    intro he
    have heq : (F w) =ᶠ[𝓝 0] fun _ => F w 0 := by
      change ∀ᶠ t in 𝓝 (0 : ℂ), F w t = F w 0
      simpa only [not_ne_iff] using he
    have hball := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self hR) heq
    have hs' : F w s = F w 0 := hball (hsphereR hs)
    have h := hwb s hs
    rw [hs'] at h
    linarith
  have hsep (t : ℂ) (ht : t ∈ sphere 0 r) : δ / 2 ≤ ‖F w t - F w 0‖ := by
    linarith [hwb t ht, norm_sub_norm_le (F w t) (F w 0)]
  have hz : (0 : ℂ) ∈ ball (F w 0) ((δ / 2) / 2) := by
    rw [mem_ball, dist_zero_left]
    linarith
  obtain ⟨t, ht, ht0⟩ := hdiff.ball_subset_image_closedBall hr hsep hnonconstant hz
  exact ⟨t, hw t (closedBall_subset_closedBall hrR.le ht), ht0⟩

end CodexAIGC.AnalyticSliceZero

#print axioms CodexAIGC.AnalyticSliceZero.eventually_exists
