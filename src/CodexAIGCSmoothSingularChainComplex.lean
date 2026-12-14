import CodexAIGCSmoothSingularSimplicialSet
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Actual smooth singular chains and their comparison with continuous
singular chains use mathlib's categorical coproduct/alternating-face chain
complex. Square-zero is derived from the simplicial backend; no smoothing
quasi-isomorphism, Stokes or integration conclusion is assumed. -/
noncomputable section
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothSingularChainComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (smoothSingularSet (M := M) I).chainComplex (ModuleCat.of ℝ ℝ)

def smoothSingularChainComparison :
    smoothSingularChainComplex (M := M) I ⟶
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
        (ModuleCat.of ℝ ℝ)).obj (TopCat.of M) :=
  SSet.chainComplexMap (smoothSingularInclusion (M := M) I) (ModuleCat.of ℝ ℝ)

theorem smoothSingularChainComplex_squared (n : ℕ) :
    (smoothSingularChainComplex (M := M) I).d (n+2) (n+1) ≫
      (smoothSingularChainComplex (M := M) I).d (n+1) n = 0 :=
  (smoothSingularChainComplex (M := M) I).d_comp_d _ _ _

theorem smoothSingularChainComparison_generator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (Opposite.op (SimplexCategory.mk n))) :
    (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      (smoothSingularChainComparison (M := M) I).f n =
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ.1 :=
  SSet.ι_chainComplexMap_f (smoothSingularSet (M := M) I)
    (TopCat.toSSet.obj (TopCat.of M)) (smoothSingularInclusion (M := M) I)
      (ModuleCat.of ℝ ℝ) σ

theorem smoothSingularChainComplex_boundary {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (Opposite.op (SimplexCategory.mk (n+1)))) :
    (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      (smoothSingularChainComplex (M := M) I).d (n+1) n =
    ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
      (smoothSingularSet (M := M) I).ιChainComplex
        ((smoothSingularSet (M := M) I).δ i σ) :=
  SSet.ιChainComplex_d (smoothSingularSet (M := M) I) (ModuleCat.of ℝ ℝ) σ

end CodexAIGC.MixedHodge.SmoothSingular
