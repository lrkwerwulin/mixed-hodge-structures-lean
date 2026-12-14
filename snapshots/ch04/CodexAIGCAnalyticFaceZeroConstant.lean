import CodexAIGCAnalyticFacePrimitive
import CodexAIGCClosedZeroFormConstant

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Filter Set Metric
open scoped Topology

namespace CodexAIGC.AnalyticFaceZeroConstant

open AlternatingCoordinateExpansion AnalyticCoordinateFaceRestriction AnalyticFacePrimitive
variable {d : ℕ}

/-- An actual analytic zero-form whose tangential differential vanishes
on a coordinate face is locally constant on that face. The face must
pass through the center; no condition concerns the number of other faces. -/
theorem locally_constant (S : Finset (Fin d)) {x : E d}
    (hx : ∀ i ∈ S, x i = 0) {a : E d → Form d 0}
    (ha : AnalyticAt ℂ a x)
    (hc : ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i = 0) →
      (extDeriv a z).compContinuousLinearMap (project S) = 0) :
    ∀ᶠ z in 𝓝 x, (∀ i ∈ S, z i = 0) → a z = a x := by
  let g := pullback S a
  have hP : Tendsto (project S) (𝓝 x) (𝓝 x) := by
    simpa only [project_eq_self hx] using
      (project S).continuous.continuousAt.tendsto (x := x)
  have hproj (z : E d) (i : Fin d) (hi : i ∈ S) : project S z i = 0 := by
    rw [project_apply, if_pos hi]
  have hclosed : ∀ᶠ z in 𝓝 x, extDeriv g z = 0 := by
    filter_upwards [hP.eventually ha.eventually_analyticAt, hP.eventually hc] with z hA hC
    exact (AnalyticFacePrimitive.exterior S hA.differentiableAt).trans (hC (hproj z))
  have hgood : ∀ᶠ z in 𝓝 x, AnalyticAt ℂ g z ∧ extDeriv g z = 0 :=
    ((AnalyticFacePrimitive.analyticAt S hx ha).eventually_analyticAt).and hclosed
  obtain ⟨U, hU, hOpen, hxU⟩ := _root_.eventually_nhds_iff.mp hgood
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hOpen x hxU
  have hg : DifferentiableOn ℂ g (ball x r) := fun z hz =>
    (hU z (hsub hz)).1.differentiableAt.differentiableWithinAt
  obtain ⟨k, hk⟩ := ClosedZeroFormConstant.exists_value isOpen_ball
    (convex_ball x r).isPreconnected g hg (fun z hz => (hU z (hsub hz)).2)
  have hface_value (z : E d) (hz : ∀ i ∈ S, z i = 0) : g z = a z := by
    dsimp only [g, pullback]
    rw [project_eq_self hz]
    apply ContinuousAlternatingMap.ext
    intro v
    change a z (fun i : Fin 0 => project S (v i)) = a z v
    exact congrArg (a z) (Subsingleton.elim _ _)
  filter_upwards [ball_mem_nhds x hr] with z hz hface
  exact (hface_value z hface).symm.trans
    ((hk hz).trans ((hk (mem_ball_self hr)).symm.trans (hface_value x hx)))

end CodexAIGC.AnalyticFaceZeroConstant

#print axioms CodexAIGC.AnalyticFaceZeroConstant.locally_constant
