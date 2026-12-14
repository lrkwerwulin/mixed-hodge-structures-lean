import CodexAIGCManifoldChartExteriorDerivativeOverlap
import CodexAIGCLocalPullbackEvaluation

/-! Chart-independent actual tangent-fiber values of the exterior
derivative. The chart compatibility is derived from the verified local
chain rule and chart derivative round trips, not supplied as an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def derivativeValueInChart {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ x : M) (hx : x ∈ (extChartAt I x₀).source) : FormFiber I (n+1) x :=
  (LocalDifferentialForms.evaluation (n+1) (extChartAt I x₀ x)
    ((extChartAt I x₀).map_source hx) (chartExteriorDerivative I α x₀)).compContinuousLinearMap
      (mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x)

theorem derivativeValueInChart_independent {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ y₀ x : M) (hx : x ∈ (extChartAt I x₀).source)
    (hy : x ∈ (extChartAt I y₀).source) :
    derivativeValueInChart I α y₀ x hy = derivativeValueInChart I α x₀ x hx := by
  let z := extChartAt I y₀ x
  have hz : z ∈ chartOverlapDomain I x₀ y₀ :=
    ⟨(extChartAt I y₀).map_source hy, by
      change (extChartAt I y₀).symm (extChartAt I y₀ x) ∈ (extChartAt I x₀).source
      rw [(extChartAt I y₀).left_inv hy]
      exact hx⟩
  have h := congrArg (LocalDifferentialForms.evaluation (n+1) z hz)
    (chartExteriorDerivative_overlap I α x₀ y₀)
  have hr := evaluation_formRestriction
    (inter_subset_left : chartOverlapDomain I x₀ y₀ ⊆ (extChartAt I y₀).target)
    (n+1) (chartExteriorDerivative I α y₀) z hz
  have hp := evaluation_pullbackOn (chartOverlapDomain_isOpen I x₀ y₀).uniqueDiffOn
    (chartTransition I x₀ y₀) (chartTransition_contDiffOn I x₀ y₀)
    (chartTransition_mapsTo I x₀ y₀) (n+1) (chartExteriorDerivative I α x₀) z hz
  have heval := hr.symm.trans (h.trans hp)
  have hf := chartTransitionDerivative_eq_fderiv I x₀ y₀ x hx hy
  rw [←fderivWithin_of_isOpen (chartOverlapDomain_isOpen I x₀ y₀) hz] at hf
  have ht : chartTransition I x₀ y₀ z = extChartAt I x₀ x := by
    change extChartAt I x₀ ((extChartAt I y₀).symm (extChartAt I y₀ x)) = _
    rw [(extChartAt I y₀).left_inv hy]
  simp only [ht,←hf] at heval
  unfold derivativeValueInChart
  rw [heval]
  have hround := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := I) (x := y₀) (y := x) hy
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    chartTransitionDerivative,Function.comp_def]
  apply congrArg (LocalDifferentialForms.evaluation (n+1) (extChartAt I x₀ x)
    ((extChartAt I x₀).map_source hx) (chartExteriorDerivative I α x₀))
  funext i
  have hi := congrArg (fun L => L (v i)) hround
  exact congrArg (mfderiv I 𝓘(ℝ,E) (extChartAt I x₀) x) hi

def exteriorDerivativeValues {n : ℕ} (α : SmoothForm (M := M) I n) :
    ∀ x : M, FormFiber I (n+1) x :=
  fun x => derivativeValueInChart I α x x (mem_extChartAt_source x)

theorem exteriorDerivativeValues_eq_chart {n : ℕ} (α : SmoothForm (M := M) I n)
    (x₀ x : M) (hx : x ∈ (extChartAt I x₀).source) :
    exteriorDerivativeValues I α x = derivativeValueInChart I α x₀ x hx :=
  derivativeValueInChart_independent I α x₀ x x hx (mem_extChartAt_source x)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
