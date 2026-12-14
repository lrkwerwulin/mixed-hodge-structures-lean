import CodexAIGCManifoldPullbackPointValues

/-! The actual domain and map of a smooth-map pullback in two charts. -/
noncomputable section
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N]

def pullbackChartDomain (f : M → N) (x₀ : M) (y₀ : N) : Set E :=
  (extChartAt I x₀).target ∩
    (extChartAt I x₀).symm ⁻¹' (f ⁻¹' (extChartAt J y₀).source)

def pullbackChartMap (f : M → N) (x₀ : M) (y₀ : N) : E → F :=
  (extChartAt J y₀) ∘ f ∘ (extChartAt I x₀).symm

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem pullbackChartMap_mapsTo (f : M → N) (x₀ : M) (y₀ : N) :
    MapsTo (pullbackChartMap I J f x₀ y₀)
      (pullbackChartDomain I J f x₀ y₀) (extChartAt J y₀).target := by
  intro z hz
  exact (extChartAt J y₀).map_source hz.2

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
theorem pullbackChartDomain_center (f : M → N) (x₀ : M) :
    extChartAt I x₀ x₀ ∈ pullbackChartDomain I J f x₀ (f x₀) := by
  constructor
  · exact (extChartAt I x₀).map_source (mem_extChartAt_source x₀)
  · change f ((extChartAt I x₀).symm (extChartAt I x₀ x₀)) ∈ (extChartAt J (f x₀)).source
    rw [(extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
    exact mem_extChartAt_source (f x₀)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
