import CodexAIGCManifoldExteriorDerivativeLaws
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! The actual global de Rham cochain complex of smooth sections, using
the derived global exterior derivative and its genuine square-zero law. -/
noncomputable section
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldDeRhamComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of ℝ (SmoothForm (M := M) I n))
    (fun n => ModuleCat.ofHom (exteriorDerivativeLinear I n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      exact exteriorDerivative_squared I α)

@[simp] theorem manifoldDeRhamComplex_X (n : ℕ) :
    (manifoldDeRhamComplex (M := M) I).X n = ModuleCat.of ℝ (SmoothForm (M := M) I n) := rfl

@[simp] theorem manifoldDeRhamComplex_d (n : ℕ) :
    (manifoldDeRhamComplex (M := M) I).d n (n+1) =
      ModuleCat.ofHom (exteriorDerivativeLinear I n) := by
  simp [manifoldDeRhamComplex,CochainComplex.of.d]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
