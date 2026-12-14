import CodexAIGCNativeSmoothInverseCochainIsos
import CodexAIGCManifoldChartBallMaps
import CodexAIGCBallIntegrationQuasiIso
import CodexAIGCSmoothSingularIntegrationAllNaturality

/-! Actual chart maps transport the proved ball integral comparison to
chart-ball neighborhoods of any finite-dimensional boundaryless manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex Metric TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

theorem manifoldChartBallIntegration_quasiIso (x₀ : M) (r : ℝ) (hr : 0 < r)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) :
    QuasiIso (integrationCochainMap (M := manifoldChartBallSource I x₀ r) I) := by
  let f := manifoldChartBallMap I x₀ r
  let g := manifoldChartBallInverse I x₀ r hball
  let hf := manifoldChartBallMap_contMDiff I x₀ r
  let hg := manifoldChartBallInverse_contMDiff I x₀ r hball
  have hgf : g ∘ f = id := funext (manifoldChartBallInverse_left I x₀ r hball)
  have hfg : f ∘ g = id := funext (manifoldChartBallInverse_right I x₀ r hball)
  letI : IsIso (manifoldDeRhamPullback I 𝓘(ℝ,E) f hf) := by
    change IsIso (smoothInverseDeRhamIso I 𝓘(ℝ,E) f hf g hg hgf hfg).hom
    infer_instance
  letI : IsIso (smoothSingularCochainPullback I 𝓘(ℝ,E) f hf) := by
    change IsIso (smoothInverseSingularCochainIso I 𝓘(ℝ,E) f hf g hg hgf hfg).hom
    infer_instance
  haveI : QuasiIso (integrationCochainMap (M := manifoldChartBall I x₀ r) 𝓘(ℝ,E)) :=
    ballIntegration_quasiIso (extChartAt I x₀ x₀) r hr
  rw [←quasiIso_iff_comp_left (manifoldDeRhamPullback I 𝓘(ℝ,E) f hf)
    (integrationCochainMap (M := manifoldChartBallSource I x₀ r) I)]
  rw [←integrationCochainMap_naturality]
  infer_instance

theorem exists_manifoldIntegration_quasiIso_neighborhood (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ QuasiIso (integrationCochainMap (M := U) I) := by
  obtain ⟨r,hr,hball⟩ := exists_manifoldChartBall I x₀
  exact ⟨manifoldChartBallSource I x₀ r,manifoldChartBallSource_center I x₀ hr,
    manifoldChartBallIntegration_quasiIso I x₀ r hr hball⟩

end CodexAIGC.MixedHodge.SmoothSingular
