import CodexAIGCAnalyticRealAtlas
import CodexAIGCManifoldCoefficientChartDictionary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Bundle
open Bundle FiberBundle TopologicalSpace CategoryTheory
namespace CodexAIGC.HolomorphicFormRealValues
open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open AnalyticRealAtlas
variable (X : AnalyticManifold) (V : Opens X.space) (p : ℕ)

def values (a : HolomorphicForm X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ y : V, CoefficientFormFiber (𝓘(ℝ,Coordinates X)) ℂ p y := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  intro y
  exact ((a.val (selectedAtlasChart X y.val) ((selectedAtlasChart X y.val).val y.val)).restrictScalars ℝ).compContinuousLinearMap
    (tangentCoordinateMap X V y)

theorem formula (a : HolomorphicForm X V p) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    ∀ (y : V) (v : Fin p → TangentSpace (𝓘(ℝ,Coordinates X)) y),
      values X V p a y v =
        a.val (selectedAtlasChart X y.val) ((selectedAtlasChart X y.val).val y.val)
          (fun j => tangentCoordinateMap X V y (v j)) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  intro y v
  rfl

def linear :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    HolomorphicForm X V p →ₗ[ℂ]
      (∀ y : V, CoefficientFormFiber (𝓘(ℝ,Coordinates X)) ℂ p y) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact {
    toFun := values X V p
    map_add' := by intro a b;funext y;ext v;rfl
    map_smul' := by intro r a;funext y;ext v;rfl }

end CodexAIGC.HolomorphicFormRealValues
