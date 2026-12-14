import CodexAIGCManifoldPathIntegration
import CodexAIGCExtendedSmoothSingularSimplex

/-! Integration over a zero simplex is actual evaluation at its unique
standard-simplex vertex, using its genuine underlying continuous map. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [I.Boundaryless]

def ExtendedSimplex.zeroIntegral (s : ExtendedSimplex (M := M) I 0) :
    SmoothForm (M := M) I 0 →ₗ[ℝ] ℝ :=
  zeroFormPointIntegral I (s.continuousSimplex I (stdSimplex.vertex (S := ℝ) (0 : Fin 1)))

omit [I.Boundaryless] in
theorem ExtendedSimplex.zeroIntegral_eq_of_continuousSimplex_eq
    (s t : ExtendedSimplex (M := M) I 0)
    (h : s.continuousSimplex I = t.continuousSimplex I) :
    s.zeroIntegral = t.zeroIntegral := by
  unfold ExtendedSimplex.zeroIntegral
  rw [h]

end CodexAIGC.MixedHodge.SmoothSingular
