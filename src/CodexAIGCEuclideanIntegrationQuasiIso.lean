import CodexAIGCNativeModelDeRhamPositiveExact
import CodexAIGCEuclideanSmoothSingularPositiveCohomology
import CodexAIGCSmoothSingularIntegrationZeroComparison
import Mathlib.Algebra.Homology.QuasiIso

/-! The actual integral cochain map is a quasi-isomorphism on a
finite-dimensional real model space, in every degree. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem euclideanIntegration_homologyMap_isIso (n : ℕ) :
    IsIso (homologyMap (integrationCochainMap (M := E) 𝓘(ℝ,E)) n) := by
  by_cases hn : n = 0
  · subst n
    infer_instance
  · exact (euclideanDeRham_isZero_homology n hn).isIso
      (euclideanSmoothSingularCochain_isZero_homology (0:E) n hn) _

theorem euclideanIntegration_quasiIso :
    QuasiIso (integrationCochainMap (M := E) 𝓘(ℝ,E)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact euclideanIntegration_homologyMap_isIso n

end CodexAIGC.MixedHodge.SmoothSingular
