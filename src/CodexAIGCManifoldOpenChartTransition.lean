import CodexAIGCManifoldOpenInclusionDerivative
import CodexAIGCManifoldChartTransitionCalculus

/-! Inherited extended-chart inverses and actual transition derivatives
on opens agree with their ambient counterparts on their genuine domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openInclusion_extChartAt_symm {U V : Opens M} (h : U ≤ V) (x : U)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    Opens.inclusion h ((extChartAt I x).symm z) =
      (extChartAt I (Opens.inclusion h x)).symm z := by
  have hx := (extChartAt I x).map_target hz
  have hxV : Opens.inclusion h ((extChartAt I x).symm z) ∈
      (extChartAt I (Opens.inclusion h x)).source := by
    simpa only [extChartAt_source,Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hx
  have he : extChartAt I (Opens.inclusion h x)
      (Opens.inclusion h ((extChartAt I x).symm z)) = z := by
    rw [openInclusion_extChartAt]
    exact (extChartAt I x).right_inv hz
  have hzV := (extChartAt I (Opens.inclusion h x)).map_source hxV
  rw [he] at hzV
  exact ((extChartAt I (Opens.inclusion h x)).eq_symm_apply hxV hzV).mpr he

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openInclusion_chartTransition {U V : Opens M} (h : U ≤ V) (x₀ y₀ : U)
    {z : E} (hz : z ∈ (extChartAt I y₀).target) :
    chartTransition I (Opens.inclusion h x₀) (Opens.inclusion h y₀) z =
      chartTransition I x₀ y₀ z := by
  unfold chartTransition
  change extChartAt I (Opens.inclusion h x₀)
      ((extChartAt I (Opens.inclusion h y₀)).symm z) = _
  rw [←openInclusion_extChartAt_symm I h y₀ hz,openInclusion_extChartAt]
  rfl

omit [IsManifold I ∞ M] in
theorem openInclusion_chartTransition_fderiv {U V : Opens M} (h : U ≤ V) (x₀ y₀ : U)
    {z : E} (hz : z ∈ (extChartAt I y₀).target) :
    fderiv ℝ (chartTransition I (Opens.inclusion h x₀) (Opens.inclusion h y₀)) z =
      fderiv ℝ (chartTransition I x₀ y₀) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_extChartAt_target (I := I) y₀).mem_nhds hz] with w hw
  exact openInclusion_chartTransition I h x₀ y₀ hw

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
