import CodexAIGCManifoldFormLocalChartRealization

/-! Actual alternating-form overlap precomposition, with derivatives of
the actual extended charts. The round-trip identity is proved by the
manifold inverse-chart derivative theorem, including the relative range. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def chartTransitionDerivative (x₀ y₀ x : M) : E →L[ℝ] E :=
  (mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x).comp
    (mfderivWithin 𝓘(ℝ,E) I (extChartAt I y₀).symm (range I) (extChartAt I y₀ x))

theorem bundleCoefficients_overlap {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ y₀ x : M) (hx : x ∈ (chartAt H x₀).source)
    (hy : x ∈ (chartAt H y₀).source) :
    bundleCoefficients I α y₀ x =
      (bundleCoefficients I α x₀ x).compContinuousLinearMap
        (chartTransitionDerivative I x₀ y₀ x) := by
  rw [bundleCoefficients_eq_inverseChartDerivative I α y₀ x hy,
    bundleCoefficients_eq_inverseChartDerivative I α x₀ x hx]
  have hx' : x ∈ (extChartAt I x₀).source := by simpa only [extChartAt_source] using hx
  have hround := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := I) (x := x₀) (y := x) hx'
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    chartTransitionDerivative,Function.comp_def]
  apply congrArg (α x)
  funext i
  have hi := congrArg (fun L => L
    (mfderivWithin 𝓘(ℝ,E) I (extChartAt I y₀).symm (range I)
      (extChartAt I y₀ x) (v i))) hround
  change mfderivWithin 𝓘(ℝ,E) I (extChartAt I y₀).symm (range I)
      (extChartAt I y₀ x) (v i) =
    mfderivWithin 𝓘(ℝ,E) I (extChartAt I x₀).symm (range I)
      (extChartAt I x₀ x)
      (mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x
        (mfderivWithin 𝓘(ℝ,E) I (extChartAt I y₀).symm (range I)
          (extChartAt I y₀ x) (v i)))
  exact hi.symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
