import CodexAIGCSimplicialCochainMapLinearLift
import CodexAIGCSmoothSingularCubeIntegralStokes
import CodexAIGCSmoothSingularCochainComplex
import CodexAIGCManifoldDeRhamComplex

/-! Actual integration in all degrees is a native cochain map. Its
signed-face differential identity is proved from the genuine Stokes
theorem, rather than supplied as an additional compatibility assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def integrationSimplexEvaluation (n : ℕ)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (manifoldDeRhamComplex (M := M) I).X n →ₗ[ℝ] ℝ :=
  smoothSingularCubeIntegral σ

lemma integrationSimplexEvaluation_d (n : ℕ)
    (α : (manifoldDeRhamComplex (M := M) I).X n)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk (n+1)))) :
    integrationSimplexEvaluation I (n+1) σ
      (((manifoldDeRhamComplex (M := M) I).d n (n+1)).hom α) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val •
        integrationSimplexEvaluation I n ((smoothSingularSet (M := M) I).δ i σ) α := by
  rw [manifoldDeRhamComplex_d]
  change smoothSingularCubeIntegral σ (exteriorDerivative I α) =
    ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      smoothSingularCubeIntegral ((smoothSingularSet (M := M) I).δ i σ) α
  simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using
    smoothSingularCubeIntegral_exteriorDerivative σ α

def integrationCochainMap :
    manifoldDeRhamComplex (M := M) I ⟶ smoothSingularCochainComplex (M := M) I :=
  simplexEvaluationCochainMap (smoothSingularSet (M := M) I)
    (manifoldDeRhamComplex (M := M) I) (integrationSimplexEvaluation I)
    (integrationSimplexEvaluation_d I)

lemma integrationCochainMap_generator (n : ℕ)
    (α : SmoothForm (M := M) I n)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    smoothCochainSimplexEvaluation I σ (((integrationCochainMap I).f n).hom α) =
      smoothSingularCubeIntegral σ α := by
  exact simplexEvaluationCochainMap_generator (smoothSingularSet (M := M) I)
    (manifoldDeRhamComplex (M := M) I) (integrationSimplexEvaluation I)
    (integrationSimplexEvaluation_d I) n α σ

end CodexAIGC.MixedHodge.SmoothSingular
