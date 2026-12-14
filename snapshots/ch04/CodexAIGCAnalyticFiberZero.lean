import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

/-- A strictly smaller modulus at the center than on the boundary forces
a zero inside the disk, by the maximum principle for the reciprocal. -/
theorem exists_zero_of_boundary_norm_gt_center {f : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hf : DiffContOnCl ℂ f (ball z r)) (hr : 0 < r)
    (hbd : ∀ w ∈ sphere z r, ‖f z‖ < ‖f w‖) :
    ∃ w ∈ ball z r, f w = 0 := by
  by_contra! h
  have hnon (w : ℂ) (hw : w ∈ closedBall z r) : f w ≠ 0 := by
    rw [← ball_union_sphere] at hw
    rcases hw with hw | hw
    · exact h w hw
    · exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hbd w hw))
  have hclosure (w : ℂ) (hw : w ∈ closure (ball z r)) : f w ≠ 0 :=
    hnon w (closure_ball_subset_closedBall hw)
  let g : ℂ → ℂ := fun w => (f w)⁻¹
  have hg : DiffContOnCl ℂ g (ball z r) :=
    ⟨hf.differentiableOn.inv (fun w hw => hnon w (ball_subset_closedBall hw)),
      hf.continuousOn.inv₀ hclosure⟩
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x := z) (r := r)) ⟨z, mem_ball_self hr⟩ hg
  have hW : w ∈ sphere z r := frontier_ball_subset_sphere hw
  have hn : ‖g z‖ ≤ ‖g w‖ := hmax (subset_closure (mem_ball_self hr))
  have hlt : ‖g w‖ < ‖g z‖ := by
    change ‖(f w)⁻¹‖ < ‖(f z)⁻¹‖
    rw [norm_inv, norm_inv]
    exact (inv_lt_inv₀ (norm_pos_iff.mpr (hnon w (sphere_subset_closedBall hW)))
      (norm_pos_iff.mpr (hnon z (mem_closedBall_self hr.le)))).mpr (hbd w hW)
  exact (not_lt_of_ge hn) hlt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An isolated zero in an analytic complex line persists under small
changes of the transverse parameter, in any prescribed disk about the zero. -/
theorem eventually_exists_zero_of_analytic_fiber {F : E × ℂ → ℂ} {a : E} {z : ℂ}
    (hF : AnalyticAt ℂ F (a, z)) (hzero : F (a, z) = 0)
    (hn : ¬ ∀ᶠ w in 𝓝 z, F (a, w) = 0) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ b in 𝓝 a, ∃ w ∈ ball z R, F (b, w) = 0 := by
  let U : Set (E × ℂ) := {p | AnalyticAt ℂ F p}
  have hU : IsOpen U := isOpen_analyticAt ℂ F
  have hFc : ContinuousOn F U := fun _ h => h.continuousAt.continuousWithinAt
  have fiberAnalytic (b : E) (v : ℂ) (hv : (b, v) ∈ U) :
      AnalyticAt ℂ (fun w => F (b, w)) v :=
    hv.comp (analyticAt_const.prod analyticAt_id)
  have hz := fiberAnalytic a z hF
  have hnz : ∀ᶠ w in 𝓝[≠] z, F (a, w) ≠ 0 :=
    hz.eventually_eq_zero_or_eventually_ne_zero.resolve_left hn
  have ht : ∀ᶠ w in 𝓝 z, (a, w) ∈ U := by
    have hc : Continuous (fun w : ℂ => (a, w)) := continuous_const.prodMk continuous_id
    exact hc.continuousAt.tendsto.eventually (hU.mem_nhds hF)
  obtain ⟨ρ, hρ, hsmall⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ht.and (eventually_nhdsWithin_iff.mp hnz))
  let r := min ρ (R / 2)
  have hr : 0 < r := lt_min hρ (half_pos hR)
  have hsub : closedBall z r ⊆ closedBall z ρ := closedBall_subset_closedBall (min_le_left _ _)
  have hBall : ({a} : Set E) ×ˢ closedBall z r ⊆ U := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    have hb' : b = a := hb
    subst b
    exact (hsmall (hsub hw)).1
  obtain ⟨A₀, V₀, hAo, _, hA, hV, hAV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall z r) hU hBall
  have ha : a ∈ A₀ := hA (mem_singleton a)
  have hFiber (b : E) (hb : b ∈ A₀) : AnalyticOnNhd ℂ (fun w => F (b, w)) (closedBall z r) :=
    fun w hw => fiberAnalytic b w (hAV ⟨hb, hV hw⟩)
  obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere z r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hFiber a ha).continuousOn.mono sphere_subset_closedBall).norm
  let δ := ‖F (a, w₀)‖ / 2
  have hPos : 0 < ‖F (a, w₀)‖ :=
    norm_pos_iff.mpr ((hsmall (hsub (sphere_subset_closedBall hw₀))).2
      (ne_of_mem_sphere hw₀ hr.ne.symm))
  have hδ : 0 < δ := half_pos hPos
  let W := U ∩ F ⁻¹' {v | δ < ‖v‖}
  have hW : IsOpen W := hFc.isOpen_inter_preimage hU (isOpen_lt continuous_const continuous_norm)
  have hWS : ({a} : Set E) ×ˢ sphere z r ⊆ W := by
    rintro ⟨b, w⟩ ⟨hb, hw⟩
    have hb' : b = a := hb
    subst b
    refine ⟨hBall ⟨mem_singleton a, sphere_subset_closedBall hw⟩, ?_⟩
    exact (div_lt_self hPos (by norm_num)).trans_le (hmin hw)
  obtain ⟨A₁, V₁, hA₁, _, hA₁a, hV₁, hAV₁⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere z r) hW hWS
  let j : E → E × ℂ := fun b => (b, z)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hFj : ContinuousAt F (j a) := hF.continuousAt
  have hcen : ContinuousAt (fun b : E => F (b, z)) a := hFj.comp hj.continuousAt
  have hCenterNear : ∀ᶠ b in 𝓝 a, ‖F (b, z)‖ < δ := by
    have hm : F (a, z) ∈ {v : ℂ | ‖v‖ < δ} := by
      change ‖F (a, z)‖ < δ
      rw [hzero, norm_zero]
      exact hδ
    have hN : {v : ℂ | ‖v‖ < δ} ∈ 𝓝 (F (a, z)) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hm
    exact hcen.tendsto.eventually hN
  filter_upwards [hAo.mem_nhds ha, hA₁.mem_nhds (hA₁a (mem_singleton a)), hCenterNear] with b hb hb₁ hbz
  have hbda (w : ℂ) (hw : w ∈ sphere z r) : ‖F (b, z)‖ < ‖F (b, w)‖ :=
    hbz.trans ((hAV₁ ⟨hb₁, hV₁ hw⟩).2)
  have hBC : DiffContOnCl ℂ (fun w => F (b, w)) (ball z r) := by
    refine ⟨(hFiber b hb).differentiableOn.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball z hr.ne.symm]
    exact (hFiber b hb).continuousOn
  obtain ⟨w, hw, hFw⟩ := exists_zero_of_boundary_norm_gt_center hBC hr hbda
  have hrR : r ≤ R := (min_le_right _ _).trans (half_le_self hR.le)
  exact ⟨w, ball_subset_ball hrR hw, hFw⟩

#print axioms exists_zero_of_boundary_norm_gt_center
#print axioms eventually_exists_zero_of_analytic_fiber

end CodexAIGC.ComplexAnalysis
