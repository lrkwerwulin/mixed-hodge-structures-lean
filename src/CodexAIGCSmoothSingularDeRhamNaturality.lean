import CodexAIGCSmoothSingularSimplexRestriction

/-! Genuine pullback forms on smooth simplex neighborhoods commute with
affine face/degeneracy restriction and actual exterior differentiation. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def ExtendedSimplex.formPullback {n k : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I k) :
    SmoothForm (M := s.neighborhood) 𝓘(ℝ,Fin (n+1) → ℝ) k :=
  pullback 𝓘(ℝ,Fin (n+1) → ℝ) I s.extension s.smooth α

theorem ExtendedSimplex.formPullback_exteriorDerivative {n k : ℕ}
    (s : ExtendedSimplex (M := M) I n) (α : SmoothForm (M := M) I k) :
    exteriorDerivative 𝓘(ℝ,Fin (n+1) → ℝ) (s.formPullback α) =
      s.formPullback (exteriorDerivative I α) :=
  exteriorDerivative_pullback 𝓘(ℝ,Fin (n+1) → ℝ) I s.extension s.smooth α

omit [I.Boundaryless] in
theorem ExtendedSimplex.formPullback_restrict {m n k : ℕ}
    (s : ExtendedSimplex (M := M) I n) (f : Fin (m+1) → Fin (n+1))
    (α : SmoothForm (M := M) I k) :
    (s.restrict f).formPullback α =
      pullback 𝓘(ℝ,Fin (m+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ)
        (s.restrictionMap f) (s.restrictionMap_contMDiff f) (s.formPullback α) :=
  pullback_comp 𝓘(ℝ,Fin (m+1) → ℝ) 𝓘(ℝ,Fin (n+1) → ℝ) I
    (s.restrictionMap f) (s.restrictionMap_contMDiff f) s.extension s.smooth α

end CodexAIGC.MixedHodge.SmoothSingular
