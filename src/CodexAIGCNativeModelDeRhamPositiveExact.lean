import CodexAIGCNativeModelStarConvexPoincare
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.QuasiIso

/-! Positive exactness of the actual native de Rham complexes follows
from the proved primitive theorem, without an exactness hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem modelOpenDeRham_exactAt (U : Opens E) (a : E)
    (hstar : StarConvex ℝ a (U : Set E)) (n : ℕ) :
    (manifoldDeRhamComplex (M := U) 𝓘(ℝ,E)).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro α hα
  change ((manifoldDeRhamComplex (M := U) 𝓘(ℝ,E)).d (n+1) ((n+1)+1)) α = 0 at hα
  rw [manifoldDeRhamComplex_d] at hα
  change exteriorDerivative 𝓘(ℝ,E) α = 0 at hα
  change ∃ β : SmoothForm (M := U) 𝓘(ℝ,E) n,
    ((manifoldDeRhamComplex (M := U) 𝓘(ℝ,E)).d n (n+1)) β = α
  rw [manifoldDeRhamComplex_d]
  change ∃ β : SmoothForm (M := U) 𝓘(ℝ,E) n, exteriorDerivative 𝓘(ℝ,E) β = α
  exact modelOpenClosedForm_exact U a hstar n α hα

theorem euclideanDeRham_exactAt (n : ℕ) (hn : n ≠ 0) :
    (manifoldDeRhamComplex (M := E) 𝓘(ℝ,E)).ExactAt n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [HomologicalComplex.exactAt_iff' _ m (m+1) (m+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro α hα
  change ((manifoldDeRhamComplex (M := E) 𝓘(ℝ,E)).d (m+1) ((m+1)+1)) α = 0 at hα
  rw [manifoldDeRhamComplex_d] at hα
  change exteriorDerivative 𝓘(ℝ,E) α = 0 at hα
  change ∃ β : SmoothForm (M := E) 𝓘(ℝ,E) m,
    ((manifoldDeRhamComplex (M := E) 𝓘(ℝ,E)).d m (m+1)) β = α
  rw [manifoldDeRhamComplex_d]
  change ∃ β : SmoothForm (M := E) 𝓘(ℝ,E) m, exteriorDerivative 𝓘(ℝ,E) β = α
  exact euclideanClosedForm_exact m α hα

theorem euclideanDeRham_isZero_homology (n : ℕ) (hn : n ≠ 0) :
    IsZero ((manifoldDeRhamComplex (M := E) 𝓘(ℝ,E)).homology n) :=
  (euclideanDeRham_exactAt n hn).isZero_homology

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
