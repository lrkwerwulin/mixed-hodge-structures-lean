import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology
namespace CodexAIGC.AnalyticLocalEquivalence
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem fderiv_bijective (e : OpenPartialHomeomorph E F) {x : E} (hx : x ∈ e.source)
    (he : DifferentiableAt ℂ e x) (hi : DifferentiableAt ℂ e.symm (e x)) :
    Function.Bijective (fderiv ℂ e x) := by
  have hleft : (fderiv ℂ e.symm (e x)).comp (fderiv ℂ e x) =
      ContinuousLinearMap.id ℂ E := by
    rw [← fderiv_comp x hi he]
    have h : (e.symm ∘ e) =ᶠ[nhds x] id := by
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact e.left_inv hz
    rw [h.fderiv_eq]
    exact fderiv_id
  have hright : (fderiv ℂ e x).comp (fderiv ℂ e.symm (e x)) =
      ContinuousLinearMap.id ℂ F := by
    have he' : DifferentiableAt ℂ e (e.symm (e x)) := by
      simpa only [e.left_inv hx] using he
    have hc := fderiv_comp (e x) he' hi
    rw [e.left_inv hx] at hc
    rw [← hc]
    have h : (e ∘ e.symm) =ᶠ[nhds (e x)] id := by
      filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
      exact e.right_inv hz
    rw [h.fderiv_eq]
    exact fderiv_id
  have hl : Function.LeftInverse (fderiv ℂ e.symm (e x)) (fderiv ℂ e x) := by
    intro v
    exact congrArg (fun t : E →L[ℂ] E => t v) hleft
  have hr : Function.RightInverse (fderiv ℂ e.symm (e x)) (fderiv ℂ e x) := by
    intro v
    exact congrArg (fun t : F →L[ℂ] F => t v) hright
  exact ⟨hl.injective,hr.surjective⟩

theorem analyticAt_symm [CompleteSpace E] [CompleteSpace F]
    (e : OpenPartialHomeomorph E F) {x : E} (hx : x ∈ e.source)
    (he : AnalyticAt ℂ e x) (hb : Function.Bijective (fderiv ℂ e x)) :
    AnalyticAt ℂ e.symm (e x) := by
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℂ e x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  exact e.analyticAt_symm' (i := L) hx he
    (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm

end CodexAIGC.AnalyticLocalEquivalence
