import CodexAIGCCompactParameterDerivativeBounds
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Differentiation of an actual Bochner interval
integral, with domination derived from a finite-dimensional compact ball.
No smoothness of the integral or radial homotopy identity is an input. -/
noncomputable section
open scoped ContDiff Topology Interval
namespace CodexAIGC.MixedHodge.RadialForms
open Set Metric Filter MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- Restriction of a joint differential to the spatial parameter. -/
def parameterDerivative (f : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E)

private def parameterPrecomp :
    ((ℝ × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip
    (ContinuousLinearMap.inr ℝ ℝ E)

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma parameterDerivative_contDiffOn {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (parameterDerivative f) Ω := by
  have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mp hf
  exact (parameterPrecomp (E := E) (F := F)).contDiff.comp_contDiffOn hd.2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [CompleteSpace F] in
private lemma slice_intervalIntegrable {Ω : Set (ℝ × E)}
    (f : ℝ × E → F) (hf : ContinuousOn f Ω) (y : E)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, (t, y) ∈ Ω) :
    IntervalIntegrable (fun t : ℝ => f (t, y)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun t ht => hy t ht)

omit [CompleteSpace F] in
/-- The derivative of the interval integral is the integral of the spatial
partial derivative. Only joint C∞ regularity on an open tube is assumed. -/
lemma compact_parameter_integral_hasFDerivAt
    {Ω : Set (ℝ × E)} {U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hsub : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun y => ∫ t : ℝ in (0 : ℝ)..1, f (t, y))
      (∫ t : ℝ in (0 : ℝ)..1, parameterDerivative f (t, x)) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let ε := r / 2
  have hε : 0 < ε := half_pos hr
  have hc : closedBall x ε ⊆ U := by
    intro y hy
    apply hball
    exact lt_of_le_of_lt hy (half_lt_self hr)
  have htube : Icc (0 : ℝ) 1 ×ˢ closedBall x ε ⊆ Ω := by
    intro p hp
    exact hsub ⟨hp.1, hc hp.2⟩
  have hpd := parameterDerivative_contDiffOn hΩ f hf
  obtain ⟨C, hC⟩ := compact_parameter_bound (parameterDerivative f) x ε
    (hpd.continuousOn.mono htube)
  have htime (y : E) (hy : y ∈ U) :
      IntervalIntegrable (fun t : ℝ => f (t, y)) volume 0 1 :=
    slice_intervalIntegrable f hf.continuousOn y (fun t ht => hsub ⟨ht, hy⟩)
  have hdtime : IntervalIntegrable
      (fun t : ℝ => parameterDerivative f (t, x)) volume 0 1 :=
    slice_intervalIntegrable (parameterDerivative f) hpd.continuousOn x
      (fun t ht => hsub ⟨ht, hx⟩)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := ball x ε) (bound := fun _ : ℝ => C) (ball_mem_nhds x hε)
  · filter_upwards [ball_mem_nhds x hε] with y hy
    simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      (htime y (hc (ball_subset_closedBall hy))).1.aestronglyMeasurable
  · exact htime x hx
  · simpa only [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
      hdtime.1.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t ht y hy
    rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
    exact hC t ⟨le_of_lt ht.1, ht.2⟩ y (ball_subset_closedBall hy)
  · exact intervalIntegrable_const
  · apply Filter.Eventually.of_forall
    intro t ht y hy
    rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
    have hp : (t, y) ∈ Ω := hsub
      ⟨⟨le_of_lt ht.1, ht.2⟩, hc (ball_subset_closedBall hy)⟩
    have hd := (hf.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    exact hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)

omit [CompleteSpace F] in
lemma compact_parameter_integral_fderiv
    {Ω : Set (ℝ × E)} {U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (f : ℝ × E → F) (hf : ContDiffOn ℝ ∞ f Ω)
    (hsub : Icc (0 : ℝ) 1 ×ˢ U ⊆ Ω) {x : E} (hx : x ∈ U) :
    fderiv ℝ (fun y => ∫ t : ℝ in (0 : ℝ)..1, f (t, y)) x =
      ∫ t : ℝ in (0 : ℝ)..1, parameterDerivative f (t, x) :=
  (compact_parameter_integral_hasFDerivAt hΩ hU f hf hsub hx).fderiv

end CodexAIGC.MixedHodge.RadialForms






