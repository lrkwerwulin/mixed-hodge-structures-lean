import CodexAIGCPetersSteenbrinkCh04Foundations
import CodexAIGCManifoldComplexDeRhamComplex

/-! The real smooth atlas and tangent coordinates of a complex analytic manifold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open TopologicalSpace
namespace CodexAIGC.AnalyticRealAtlas
open MixedHodge.PetersSteenbrink.Ch04

@[reducible] def atlasChartedSpace (X : AnalyticManifold) : ChartedSpace (Coordinates X) X.space where
  atlas := X.atlas
  chartAt x := Classical.choose (X.covers x)
  mem_chart_source x := (Classical.choose_spec (X.covers x)).2
  chart_mem_atlas x := (Classical.choose_spec (X.covers x)).1

theorem atlasRealManifold (X : AnalyticManifold) :
    letI := atlasChartedSpace X
    IsManifold (𝓘(ℝ, Coordinates X)) ∞ X.space := by
  letI := atlasChartedSpace X
  apply isManifold_of_contDiffOn
  intro e f he hf
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,
    Function.id_comp,Function.comp_id,Set.preimage_id,Set.range_id,Set.inter_univ,
    OpenPartialHomeomorph.coe_trans,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source]
  exact ((X.analytic_transition e he f hf).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace (n := ∞)

def selectedAtlasChart (X : AnalyticManifold) (x : X.space) : Chart X :=
  ⟨Classical.choose (X.covers x),(Classical.choose_spec (X.covers x)).1⟩

def tangentCoordinateMap (X : AnalyticManifold) (V : Opens X.space) (y : V) :
    letI := atlasChartedSpace X
    letI := atlasRealManifold X
    TangentSpace (𝓘(ℝ,Coordinates X)) y →L[ℝ] Coordinates X := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  exact (trivializationAt (Coordinates X) (TangentSpace (𝓘(ℝ,Coordinates X))) y).continuousLinearMapAt ℝ y

end CodexAIGC.AnalyticRealAtlas
