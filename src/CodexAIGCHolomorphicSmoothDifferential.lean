import CodexAIGCHolomorphicFormSmoothSection
import CodexAIGCExteriorDerivativeRestrictScalars
import CodexAIGCManifoldComplexExteriorDerivativeDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Bundle Topology
open Bundle FiberBundle TopologicalSpace CategoryTheory Filter
namespace CodexAIGC.HolomorphicSmoothDifferential
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms AnalyticRealAtlas
variable (X : AnalyticManifold) (V : Opens X.space)
local instance analyticCharted : ChartedSpace (Coordinates X) X.space := atlasChartedSpace X
local instance analyticManifold : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := atlasRealManifold X

theorem coefficients (p : ℕ) (a : HolomorphicForm X V p) (y₀ : V)
    (z : Coordinates X) (hz : z ∈ (extChartAt (𝓘(ℝ,Coordinates X)) y₀).target) :
    coefficientChartCoefficients (𝓘(ℝ,Coordinates X))
      (HolomorphicFormSmoothSection.form X V p a) y₀ z =
      (a.val (selectedAtlasChart X y₀.val) z).restrictScalars ℝ := by
  let y := (extChartAt (𝓘(ℝ,Coordinates X)) y₀).symm z
  have hy : y ∈ (chartAt (Coordinates X) y₀).source := by
    rw [← extChartAt_source (𝓘(ℝ,Coordinates X))]
    exact (extChartAt (𝓘(ℝ,Coordinates X)) y₀).map_target hz
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
    (Coordinates X) ℂ y₀ y y₀ y (HolomorphicFormRealValues.values X V p a y) = _
  rw [HolomorphicChartRealDictionary.coefficients X V p a y₀ y hy]
  have he : (selectedAtlasChart X y₀.val).val y.val = z := by
    change extChartAt (𝓘(ℝ,Coordinates X)) y₀ y = z
    exact (extChartAt (𝓘(ℝ,Coordinates X)) y₀).right_inv hz
  rw [he]

theorem coefficients_self (p : ℕ)
    (a : SmoothComplexForm (M := V) (𝓘(ℝ,Coordinates X)) p) (y : V) :
    coefficientChartCoefficients (𝓘(ℝ,Coordinates X)) a y
      (extChartAt (𝓘(ℝ,Coordinates X)) y y) = a y := by
  dsimp only [coefficientChartCoefficients,Function.comp_apply]
  rw [(extChartAt (𝓘(ℝ,Coordinates X)) y).left_inv (mem_extChartAt_source y)]
  change ContinuousAlternatingMap.inCoordinates
    (E₁ := TangentSpace (𝓘(ℝ,Coordinates X))) (E₂ := Bundle.Trivial V ℂ)
    (Coordinates X) ℂ y y y y (a y) = a y
  unfold ContinuousAlternatingMap.inCoordinates
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source (Coordinates X) y)]
  have htriv (w : ℂ) : (Bundle.Trivial.trivialization V ℂ).continuousLinearMapAt ℝ y w = w :=
    Trivialization.continuousLinearMapAt_apply_of_mem
      (R := ℝ) (Bundle.Trivial.trivialization V ℂ) (by trivial) w
  ext v
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    ContinuousLinearMap.compContinuousAlternatingMap_coe,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_apply,htriv]
  apply congrArg (a y)
  funext i
  exact (tangentBundleCore (𝓘(ℝ,Coordinates X)) V).coordChange_self
    (achart (Coordinates X) y) y (mem_chart_source (Coordinates X) y) (v i)

end CodexAIGC.HolomorphicSmoothDifferential
