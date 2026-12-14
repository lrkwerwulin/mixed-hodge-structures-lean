import CodexAIGCManifoldPullbackFunctoriality
import Mathlib.AlgebraicTopology.SingularSet

/-! An actual smooth singular simplex is represented by a smooth map on
an open neighborhood of the standard simplex. Forgetting its extension
gives the genuine continuous simplex used by mathlib's singular set.
No integration, Stokes identity or smoothing equivalence is assumed. -/
noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace CategoryTheory
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

structure ExtendedSimplex (n : ℕ) where
  neighborhood : Opens (Fin (n+1) → ℝ)
  contains : ∀ x : stdSimplex ℝ (Fin (n+1)), (x : Fin (n+1) → ℝ) ∈ neighborhood
  extension : neighborhood → M
  smooth : ContMDiff 𝓘(ℝ,Fin (n+1) → ℝ) I ∞ extension

def ExtendedSimplex.continuousSimplex {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    C(stdSimplex ℝ (Fin (n+1)), M) where
  toFun x := s.extension ⟨x,s.contains x⟩
  continuous_toFun := s.smooth.continuous.comp
    (continuous_subtype_val.subtype_mk s.contains)

def ExtendedSimplex.singularSimplex {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    (TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op (SimplexCategory.mk n)) :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op (SimplexCategory.mk n))).symm
    s.continuousSimplex

theorem ExtendedSimplex.singularSimplex_continuous {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    TopCat.toSSetObjEquiv (TopCat.of M) (Opposite.op (SimplexCategory.mk n))
      s.singularSimplex = s.continuousSimplex :=
  Equiv.apply_symm_apply _ _

end CodexAIGC.MixedHodge.SmoothSingular
