import CodexAIGCSmoothSingularCubeIntegralDescent

/-! The all-degree Stokes identity descends to the native smooth
singular simplicial subtype, with its actual delta operators. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff BigOperators
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

theorem smoothSingularCubeIntegral_exteriorDerivative {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk (n+1))))
    (α : SmoothForm (M := M) I n) :
    smoothSingularCubeIntegral σ (exteriorDerivative I α) =
      ∑ i : Fin (n+2), (-1:ℝ)^i.val *
        smoothSingularCubeIntegral ((smoothSingularSet (M := M) I).δ i σ) α := by
  let s := chosenSimplexExtension σ
  rw [smoothSingularCubeIntegral_extension σ s (chosenSimplexExtension_spec σ)]
  rw [s.cubeIntegral_stokes]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  symm
  apply smoothSingularCubeIntegral_extension
  have h := s.restrict_singularSimplex (SimplexCategory.δ i)
  rw [show s.singularSimplex I = σ.1 from chosenSimplexExtension_spec σ] at h
  exact h

end CodexAIGC.MixedHodge.SmoothSingular
