import CodexAIGCAnalyticRadialPrimitive

noncomputable section
set_option autoImplicit false

open scoped Topology
open Filter

namespace CodexAIGC.AnalyticClosedGermPrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev Form (p : ℕ) := E [⋀^Fin p]→L[ℂ] ℂ

private theorem derivative_translate [CompleteSpace E] {p : ℕ} (a : E → Form (E := E) p) (c z : E)
    (ha : AnalyticAt ℂ a (c + z)) :
    extDeriv (fun w => a (c + w)) z = extDeriv a (c + z) := by
  have ht : AnalyticAt ℂ (fun w : E => c + w) z := analyticAt_const.add analyticAt_id
  have hd (w : E) : fderiv ℂ (fun u : E => c + u) w = ContinuousLinearMap.id ℂ E :=
    (fderiv_const_add c).trans (hasFDerivAt_id w).fderiv
  have h := extDeriv_pullback (f := fun w : E => c + w)
    ha.differentiableAt (ht.contDiffAt (n := ⊤)) le_top
  have hi {n : ℕ} (v : Form (E := E) n) :
      v.compContinuousLinearMap (ContinuousLinearMap.id ℂ E) = v := by
    ext args
    rfl
  simpa only [hd, hi] using h

/-- Local analytic Poincare exactness at an arbitrary center, formulated
on the same coordinate germs used in the logarithmic weight expansion. -/
theorem exists_primitive [FiniteDimensional ℝ E] {p : ℕ} {x : E}
    {a : E → Form (E := E) (p+1)} (ha : AnalyticAt ℂ a x)
    (hc : ∀ᶠ z in 𝓝 x, extDeriv a z = 0) :
    ∃ b : E → Form (E := E) p, AnalyticAt ℂ b x ∧
      ∀ᶠ z in 𝓝 x, extDeriv b z = a z := by
  obtain ⟨V, hV, hv, hxV⟩ := eventually_nhds_iff.1 (ha.eventually_analyticAt.and hc)
  let U := (fun z : E => x + z) ⁻¹' V
  have hU : IsOpen U := hv.preimage (continuous_const.add continuous_id)
  have h0 : (0 : E) ∈ U := by
    change x + 0 ∈ V
    rw [add_zero]
    exact hxV
  let A (z : E) := a (x+z)
  have hA : AnalyticAt ℂ A 0 :=
    ha.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hz (z : E) (hz : z ∈ U) : extDeriv A z = 0 :=
    (derivative_translate a x z (hV (x+z) hz).1).trans (hV (x+z) hz).2
  obtain ⟨W, hW, hW0, _, hP, hD⟩ := AnalyticRadialPrimitive.closed_at_origin hU h0 A hA hz
  let b (z : E) := AnalyticRadialPrimitive.primitive A (-x + z)
  have hb : AnalyticAt ℂ b x :=
    (hP 0 hW0).comp_of_eq (analyticAt_const.add analyticAt_id) (neg_add_cancel x)
  have hp : Tendsto (fun z : E => -x+z) (𝓝 x) (𝓝 0) := by
    have h := (continuous_const.add continuous_id : Continuous (fun z : E => -x+z)).continuousAt.tendsto (x := x)
    change Tendsto (fun z : E => -x+z) (𝓝 x) (𝓝 (-x+x)) at h
    rwa [neg_add_cancel] at h
  refine ⟨b, hb, ?_⟩
  filter_upwards [hp.eventually (hW.mem_nhds hW0)] with z hz
  change -x + z ∈ W at hz
  rw [derivative_translate _ (-x) z (hP (-x+z) hz), hD (-x+z) hz]
  change a (x + (-x + z)) = a z
  rw [← add_assoc, add_neg_cancel, zero_add]

#print axioms exists_primitive

end CodexAIGC.AnalyticClosedGermPrimitive
