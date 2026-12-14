import CodexAIGCPetersSteenbrinkCh04Sec02Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.HolomorphicMapSmooth
open PetersSteenbrink.Ch04

theorem smooth (X Y : AnalyticManifold) (f : X.space ⟶ Y.space)
    (hf : IsHolomorphicMap X Y f) :
    letI := atlasChartedSpace X
    letI := atlasChartedSpace Y
    ContMDiff (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y)) ∞ f := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  apply contMDiff_iff.2
  refine ⟨f.hom.continuous,?_⟩
  intro x y
  let e : Chart X := ⟨chartAt (Coordinates X) x, chart_mem_atlas (Coordinates X) x⟩
  let k : Chart Y := ⟨chartAt (Coordinates Y) y, chart_mem_atlas (Coordinates Y) y⟩
  have h := ((hf e k).restrictScalars
    (𝕜 := ℝ)).contDiffOn_of_completeSpace (n := ∞)
  simpa [extChartAt, OpenPartialHomeomorph.extend, e, k, Function.comp_def] using h

end CodexAIGC.MixedHodge.HolomorphicMapSmooth
