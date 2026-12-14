import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false

open Filter Metric
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem eventually_eq_base_of_eventually_fderiv_eq_zero {f : E → F} {p : E}
    (h : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ f q)
    (hzero : ∀ᶠ q in 𝓝 p, fderiv ℂ f q = 0) :
    ∀ᶠ q in 𝓝 p, f q = f p := by
  obtain ⟨r, hr, hc⟩ := nhds_basis_ball.eventually_iff.mp (h.and hzero)
  have hd : DifferentiableOn ℂ f (ball p r) :=
    fun _ hq => (hc hq).1.differentiableWithinAt
  have hD : (ball p r).EqOn (fderiv ℂ f) 0 := fun _ hq => (hc hq).2
  filter_upwards [ball_mem_nhds p hr] with q hq
  exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected hd hD
    hq (mem_ball_self hr)

/-- On a nontrivial complex source, the derivative of a locally injective
analytic map is nonzero somewhere in every neighborhood of the given point. -/
theorem not_eventually_fderiv_eq_zero_of_analyticAt_injOn [Nontrivial E] [CompleteSpace F]
    {f : E → F} {p : E} {U : Set E}
    (hf : AnalyticAt ℂ f p) (hU : U ∈ 𝓝 p) (hinj : Set.InjOn f U) :
    ¬ ∀ᶠ q in 𝓝 p, fderiv ℂ f q = 0 := by
  intro hzero
  have hD : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ f q :=
    hf.eventually_analyticAt.mono (fun _ h => h.differentiableAt)
  have he := eventually_eq_base_of_eventually_fderiv_eq_zero hD hzero
  letI : NeBot (𝓝[≠] (0 : ℂ)) := NormedField.nhdsNE_neBot 0
  letI : NeBot (𝓝[≠] p) := Module.punctured_nhds_neBot ℂ E p
  have hm : ∀ᶠ q in 𝓝[≠] p, q ∈ U := mem_nhdsWithin_of_mem_nhds hU
  obtain ⟨q, hq, hEq, hNe⟩ := (hm.and
    ((he.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  exact hNe (hinj hq (mem_of_mem_nhds hU) hEq)

#print axioms eventually_eq_base_of_eventually_fderiv_eq_zero
#print axioms not_eventually_fderiv_eq_zero_of_analyticAt_injOn

end CodexAIGC.ComplexAnalysis
