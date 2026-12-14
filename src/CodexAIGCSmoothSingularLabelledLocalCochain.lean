import CodexAIGCSmoothSingularSimplexOpenLiftDictionary
import CodexAIGCSimplicialFirstVertexLabelEvaluation

/-! The labelled assignment is instantiated with actual local native
cochains and genuine open-lifted simplex generators, not abstract evaluation
or local-equality assumptions. -/
noncomputable section
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains
variable {E H M J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]
  (U V : J → Opens M) (hcover : ∀ x : M, ∃ j, x ∈ V j)

abbrev localCochainFamily (n : ℕ) :=
  ∀ j, Module.Dual ℝ (((smoothSingularSet (M := U j) I).chainComplex
    (ModuleCat.of ℝ ℝ)).X n)

def localSimplexSupport (n : ℕ) (j : J)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) : Prop :=
  ∀ x, TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ.1 x ∈ U j

def localSimplexEvaluation (n : ℕ) (j : J)
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (h : localSimplexSupport I U n j σ) : localCochainFamily I U n →ₗ[ℝ] ℝ where
  toFun a := a j (simplexGenerator (smoothSingularSet (M := U j) I) n
    (smoothSimplexOpenLift I (U j) σ h))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def labelledLocalCochain (n : ℕ) :
    localCochainFamily I U n →ₗ[ℝ]
      Module.Dual ℝ (((smoothSingularSet (M := M) I).chainComplex
        (ModuleCat.of ℝ ℝ)).X n) :=
  labelledSimplexCochain I V hcover n (localSimplexSupport I U n)
    (localSimplexEvaluation I U n)

end CodexAIGC.MixedHodge.SmoothSingular
