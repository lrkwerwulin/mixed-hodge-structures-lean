import CodexAIGCFiniteDimensionalAlternatingPullback
import CodexAIGCConstantVectorFormContraction

noncomputable section
set_option autoImplicit false

open Set
open scoped ContDiff

namespace CodexAIGC.SmoothCoordinateFormPullback

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℕ}

def pull (H : V → E) (a : E → E [⋀^Fin p]→L[ℝ] ℂ) (z : V) :
    V [⋀^Fin p]→L[ℝ] ℂ :=
  (a (H z)).compContinuousLinearMap (fderiv ℝ H z)

theorem smooth [FiniteDimensional ℝ V] {U : Set E} {Ω : Set V}
    {H : V → E} (hH : ContDiff ℝ ∞ H) (hMaps : MapsTo H Ω U)
    {a : E → E [⋀^Fin p]→L[ℝ] ℂ} (ha : ContDiffOn ℝ ∞ a U) :
    ContDiffOn ℝ ∞ (pull H a) Ω := by
  have hDeriv : ContDiff ℝ ∞ (fderiv ℝ H) :=
    hH.fderiv_right (by simp)
  exact FiniteDimensionalAlternatingPullback.contDiffOn
    (ha.comp hH.contDiffOn hMaps) hDeriv.contDiffOn

theorem exterior_apply {H : V → E} {a : E → E [⋀^Fin p]→L[ℝ] ℂ} {z : V}
    (hH : ContDiffAt ℝ 2 H z) (ha : DifferentiableAt ℝ a (H z)) :
    extDeriv (pull H a) z = pull H (extDeriv a) z :=
  extDeriv_pullback (f := H) (x := z) ha hH (by simp)

theorem closed {U : Set E} {Ω : Set V} (hU : IsOpen U) {H : V → E}
    (hH : ContDiff ℝ 2 H) (hMaps : MapsTo H Ω U)
    {a : E → E [⋀^Fin p]→L[ℝ] ℂ} (ha : ContDiffOn ℝ ∞ a U)
    (hClosed : EqOn (extDeriv a) 0 U) :
    EqOn (extDeriv (pull H a)) 0 Ω := by
  intro z hz
  rw [exterior_apply hH.contDiffAt
    ((ha.contDiffAt (hU.mem_nhds (hMaps hz))).differentiableAt (by simp))]
  have h := hClosed (hMaps hz)
  change extDeriv a (H z) = 0 at h
  change (extDeriv a (H z)).compContinuousLinearMap (fderiv ℝ H z) = 0
  rw [h]
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ H z)).map_zero

/-- Pullback along a periodic parameterization is periodic. -/
theorem periodic {H : V → E} (a : E → E [⋀^Fin p]→L[ℝ] ℂ) (v : V)
    (hPer : Function.Periodic H v) : Function.Periodic (pull H a) v := by
  intro z
  have hDeriv : fderiv ℝ H (z+v) = fderiv ℝ H z := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f => fderiv ℝ f z) (funext hPer)
  simp only [pull,hPer z,hDeriv]

#print axioms smooth
#print axioms exterior_apply
#print axioms closed
#print axioms periodic

end CodexAIGC.SmoothCoordinateFormPullback
