import CodexAIGCNativeModelDeRhamPositiveExact
import CodexAIGCBallSmoothSingularPositiveCohomology
import CodexAIGCSmoothSingularIntegrationZeroComparison

/-! The actual integral map induces an isomorphism in every degree on
an actual finite-dimensional real open ball. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ballDeRham_exactAt (a : E) (r : ℝ) (hr : 0 < r) (n : ℕ) (hn : n ≠ 0) :
    (manifoldDeRhamComplex (M := ballOpen a r) 𝓘(ℝ,E)).ExactAt n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact modelOpenDeRham_exactAt (ballOpen a r) a
    ((convex_ball a r).starConvex (by simpa using hr)) m

theorem ballIntegration_homologyMap_isIso (a : E) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    IsIso (homologyMap (integrationCochainMap (M := ballOpen a r) 𝓘(ℝ,E)) n) := by
  by_cases hn : n = 0
  · subst n
    infer_instance
  · exact (ballDeRham_exactAt a r hr n hn).isZero_homology.isIso
      (ballSmoothSingularCochain_isZero_homology a r hr n hn) _

theorem ballIntegration_quasiIso (a : E) (r : ℝ) (hr : 0 < r) :
    QuasiIso (integrationCochainMap (M := ballOpen a r) 𝓘(ℝ,E)) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact ballIntegration_homologyMap_isIso a r hr n

end CodexAIGC.MixedHodge.SmoothSingular
