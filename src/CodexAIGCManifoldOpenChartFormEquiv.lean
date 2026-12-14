import CodexAIGCManifoldOpenChartMaps

/-! Genuine inverse pullbacks identify native forms on a chart source
with native forms on its model-space target, and commute with actual d. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldOpenChartFormEquiv (x₀ : M) (n : ℕ) :
    SmoothForm (M := manifoldChartSource I x₀) I n ≃ₗ[ℝ]
      SmoothForm (M := manifoldChartTarget I x₀) 𝓘(ℝ,E) n :=
  { pullbackLinear 𝓘(ℝ,E) I n (manifoldOpenChartInverse I x₀)
      (manifoldOpenChartInverse_contMDiff I x₀) with
    invFun := pullback I 𝓘(ℝ,E) (manifoldOpenChartMap I x₀)
      (manifoldOpenChartMap_contMDiff I x₀)
    left_inv := by
      intro α
      change pullback I 𝓘(ℝ,E) (manifoldOpenChartMap I x₀)
        (manifoldOpenChartMap_contMDiff I x₀)
        (pullback 𝓘(ℝ,E) I (manifoldOpenChartInverse I x₀)
          (manifoldOpenChartInverse_contMDiff I x₀) α) = α
      rw [←pullback_comp I 𝓘(ℝ,E) I]
      have h : manifoldOpenChartInverse I x₀ ∘ manifoldOpenChartMap I x₀ = id :=
        funext (manifoldOpenChartInverse_left I x₀)
      simp only [h]
      exact pullback_id I α
    right_inv := by
      intro α
      change pullback 𝓘(ℝ,E) I (manifoldOpenChartInverse I x₀)
        (manifoldOpenChartInverse_contMDiff I x₀)
        (pullback I 𝓘(ℝ,E) (manifoldOpenChartMap I x₀)
          (manifoldOpenChartMap_contMDiff I x₀) α) = α
      rw [←pullback_comp 𝓘(ℝ,E) I 𝓘(ℝ,E)]
      have h : manifoldOpenChartMap I x₀ ∘ manifoldOpenChartInverse I x₀ = id :=
        funext (manifoldOpenChartInverse_right I x₀)
      simp only [h]
      exact pullback_id 𝓘(ℝ,E) α }

theorem manifoldOpenChartFormEquiv_d (x₀ : M) (n : ℕ)
    (α : SmoothForm (M := manifoldChartSource I x₀) I n) :
    exteriorDerivative 𝓘(ℝ,E) (manifoldOpenChartFormEquiv I x₀ n α) =
      manifoldOpenChartFormEquiv I x₀ (n+1) (exteriorDerivative I α) :=
  exteriorDerivative_pullback 𝓘(ℝ,E) I (manifoldOpenChartInverse I x₀)
    (manifoldOpenChartInverse_contMDiff I x₀) α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
