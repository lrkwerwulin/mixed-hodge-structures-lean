import CodexAIGCNativeChainDualCochains
import CodexAIGCSmoothSingularChainComplex

/-! Native smooth and continuous real singular cochains, with the actual
restriction chain map obtained by dualizing the smooth-chain inclusion. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothSingularCochainComplex : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  dualChainCochainComplex (smoothSingularChainComplex (M := M) I)

def continuousSingularCochainComplex : CochainComplex (ModuleCat.{0} ℝ) ℕ :=
  dualChainCochainComplex
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of M))

def smoothSingularCochainRestriction :
    continuousSingularCochainComplex (M := M) ⟶
      smoothSingularCochainComplex (M := M) I :=
  dualChainMap (smoothSingularChainComparison (M := M) I)

def smoothCochainSimplexEvaluation {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (smoothSingularCochainComplex (M := M) I).X n →ₗ[ℝ] ℝ where
  toFun φ :=
    let q : Module.Dual ℝ ((smoothSingularChainComplex (M := M) I).X n) := φ
    q (((smoothSingularSet (M := M) I).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma smoothSingularCochainRestriction_simplex {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (φ : Module.Dual ℝ
      (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℝ ℝ)).X n)) :
    smoothCochainSimplexEvaluation I σ
      (((smoothSingularCochainRestriction (M := M) I).f n).hom φ) =
      φ (((TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ.1).hom 1) := by
  change φ (((smoothSingularChainComparison (M := M) I).f n).hom
    (((smoothSingularSet (M := M) I).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)) = _
  exact congrArg φ (congrArg (fun f : ModuleCat.of ℝ ℝ ⟶ _ => f.hom 1)
    (smoothSingularChainComparison_generator I σ))

end CodexAIGC.MixedHodge.SmoothSingular
