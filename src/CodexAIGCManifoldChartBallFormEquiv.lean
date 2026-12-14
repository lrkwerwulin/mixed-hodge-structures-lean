import CodexAIGCManifoldChartBallMaps

/-! Inverse native pullbacks identify forms on the actual chart-ball
neighborhood with forms on the actual model-space open ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set Metric
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldChartBallFormEquiv (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) (n : ℕ) :
    SmoothForm (M := manifoldChartBallSource I x₀ r) I n ≃ₗ[ℝ]
      SmoothForm (M := manifoldChartBall I x₀ r) 𝓘(ℝ,E) n :=
  { pullbackLinear 𝓘(ℝ,E) I n (manifoldChartBallInverse I x₀ r hball)
      (manifoldChartBallInverse_contMDiff I x₀ r hball) with
    invFun := pullback I 𝓘(ℝ,E) (manifoldChartBallMap I x₀ r)
      (manifoldChartBallMap_contMDiff I x₀ r)
    left_inv := by
      intro α
      change pullback I 𝓘(ℝ,E) (manifoldChartBallMap I x₀ r)
        (manifoldChartBallMap_contMDiff I x₀ r)
        (pullback 𝓘(ℝ,E) I (manifoldChartBallInverse I x₀ r hball)
          (manifoldChartBallInverse_contMDiff I x₀ r hball) α) = α
      rw [←pullback_comp I 𝓘(ℝ,E) I]
      have h : manifoldChartBallInverse I x₀ r hball ∘ manifoldChartBallMap I x₀ r = id :=
        funext (manifoldChartBallInverse_left I x₀ r hball)
      simp only [h]
      exact pullback_id I α
    right_inv := by
      intro α
      change pullback 𝓘(ℝ,E) I (manifoldChartBallInverse I x₀ r hball)
        (manifoldChartBallInverse_contMDiff I x₀ r hball)
        (pullback I 𝓘(ℝ,E) (manifoldChartBallMap I x₀ r)
          (manifoldChartBallMap_contMDiff I x₀ r) α) = α
      rw [←pullback_comp 𝓘(ℝ,E) I 𝓘(ℝ,E)]
      have h : manifoldChartBallMap I x₀ r ∘ manifoldChartBallInverse I x₀ r hball = id :=
        funext (manifoldChartBallInverse_right I x₀ r hball)
      simp only [h]
      exact pullback_id 𝓘(ℝ,E) α }

theorem manifoldChartBallFormEquiv_d (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) (n : ℕ)
    (α : SmoothForm (M := manifoldChartBallSource I x₀ r) I n) :
    exteriorDerivative 𝓘(ℝ,E) (manifoldChartBallFormEquiv I x₀ r hball n α) =
      manifoldChartBallFormEquiv I x₀ r hball (n+1) (exteriorDerivative I α) :=
  exteriorDerivative_pullback 𝓘(ℝ,E) I (manifoldChartBallInverse I x₀ r hball)
    (manifoldChartBallInverse_contMDiff I x₀ r hball) α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
