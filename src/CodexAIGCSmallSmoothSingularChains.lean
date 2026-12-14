import CodexAIGCSmallSmoothSingularSimplicialSet

/-! The native free alternating-face chain complex on cover-small smooth
singular simplices, and its actual inclusion in all smooth singular chains.
Square-zero comes from the simplicial backend, not a subdivision hypothesis. -/
noncomputable section
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {J : Type} (U : J → Opens M)

def smallSmoothSingularChainComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (smallSmoothSingularSet (M := M) I U).chainComplex (ModuleCat.of ℝ ℝ)

def smallSmoothSingularChainInclusion :
    smallSmoothSingularChainComplex (M := M) I U ⟶ smoothSingularChainComplex (M := M) I :=
  SSet.chainComplexMap (smallSmoothSingularInclusion (M := M) I U) (ModuleCat.of ℝ ℝ)

lemma smallSmoothSingularChainComplex_squared (n : ℕ) :
    (smallSmoothSingularChainComplex (M := M) I U).d (n+2) (n+1) ≫
      (smallSmoothSingularChainComplex (M := M) I U).d (n+1) n = 0 :=
  (smallSmoothSingularChainComplex (M := M) I U).d_comp_d _ _ _

lemma smallSmoothSingularChainInclusion_generator {n : ℕ}
    (σ : (smallSmoothSingularSet (M := M) I U).obj
      (Opposite.op (SimplexCategory.mk n))) :
    (smallSmoothSingularSet (M := M) I U).ιChainComplex σ ≫
      (smallSmoothSingularChainInclusion (M := M) I U).f n =
    (smoothSingularSet (M := M) I).ιChainComplex σ.1 :=
  SSet.ι_chainComplexMap_f (smallSmoothSingularSet (M := M) I U)
    (smoothSingularSet (M := M) I) (smallSmoothSingularInclusion (M := M) I U)
      (ModuleCat.of ℝ ℝ) σ

end CodexAIGC.MixedHodge.SmoothSingular
