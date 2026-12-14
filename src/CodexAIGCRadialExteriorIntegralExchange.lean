import CodexAIGCCompactParameterIntegralSmoothness
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! Exterior differentiation of the actual interval
integral, using proved dominated differentiation and continuity of finite
alternation. No exterior derivative interchange is assumed. -/
noncomputable section
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set MeasureTheory ContinuousAlternatingMap
universe u
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {n : ℕ}

lemma compact_parameter_integral_extDeriv
    {Ω : Set (ℝ × E)} {U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (f : ℝ × E → E [⋀^Fin n]→L[ℝ] F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hsub : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    extDeriv (fun y => ∫ t : ℝ in (0 : ℝ)..1, f (t, y)) x =
      ∫ t : ℝ in (0 : ℝ)..1, alternatizeUncurryFin (parameterDerivative f (t, x)) := by
  have hd := parameterDerivative_contDiffOn hΩ f hf
  have hc : ContinuousOn (fun t : ℝ => parameterDerivative f (t, x))
      (Icc (0 : ℝ) 1) :=
    hd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => hsub ⟨ht, hx⟩)
  have hi : IntervalIntegrable (fun t : ℝ => parameterDerivative f (t, x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa only [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hc
  rw [extDeriv, compact_parameter_integral_fderiv hΩ hU f hf hsub hx]
  exact ((alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm hi).symm

end CodexAIGC.MixedHodge.RadialForms


