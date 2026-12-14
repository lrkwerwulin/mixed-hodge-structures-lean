import CodexAIGCSmallContinuousSingularSupportRange
import CodexAIGCContinuousSingularSubdivisionHomotopy

/-! Every vertex chain realized inside a cover-small simplex is small.
Consequently actual subdivision and its local-center homotopy preserve the
actual range of the native small-chain inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular NativeSimplicialChainSupport
variable {M : Type} [TopologicalSpace M] {J : Type} {U : J → Opens M}

lemma continuousSimplexVertexRealization_coverSmall {n k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (hσ :IsCoverSmall U (op (SimplexCategory.mk n)) σ)
    (v : Fin (k+1) → stdSimplex ℝ (Fin (n+1))) :
   IsCoverSmall U (op (SimplexCategory.mk k))
      ((continuousSimplexVertexRealization σ).app _ v) := by
  obtain ⟨j,hj⟩ := hσ
  refine ⟨j,fun x => ?_⟩
  change TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap v x) ∈ U j
  exact hj (barycentricSimplexMap v x)

lemma continuousSimplexVertexRealization_chain_mem_small {n k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (hσ :IsCoverSmall U (op (SimplexCategory.mk n)) σ)
    (x : (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+1)))).X k) :
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f k) x ∈ smallChainSupport U k := by
  have hx : x ∈ chainSupport ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) k Set.univ := by
    rw [chainSupport_univ]
    trivial
  exact chainMap_preserves_support ℝ _ k (continuousSimplexVertexRealization σ)
    Set.univ {τ |IsCoverSmall U (op (SimplexCategory.mk k)) τ}
    (fun v _ => continuousSimplexVertexRealization_coverSmall σ hσ v) x hx

lemma continuousSingularSubdivision_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport (M := M) U n,
      (continuousSingularSubdivisionComponent n) x ∈ smallChainSupport U n := by
  apply linearMap_preserves_support ℝ (TopCat.toSSet.obj (TopCat.of M)) n
    (continuousSingularSubdivisionComponent n).hom
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom (continuousSingularSubdivisionComponent_generator σ) (1 : ℝ)
  change (continuousSingularSubdivisionComponent n) (generator ℝ _ n σ) =
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n)
      ((simplexVertexSubdivision n).f n
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ continuousSimplexVertexRealization_chain_mem_small σ hσ _

lemma continuousSingularSubdivisionHomotopy_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport (M := M) U n,
      (continuousSingularSubdivisionHomotopyComponent n) x ∈ smallChainSupport U (n+1) := by
  apply linearMap_preserves_support ℝ (TopCat.toSSet.obj (TopCat.of M)) n
    (continuousSingularSubdivisionHomotopyComponent n).hom
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
    {σ |IsCoverSmall U (op (SimplexCategory.mk (n+1))) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom
    (continuousSingularSubdivisionHomotopyComponent_generator σ) (1 : ℝ)
  change (continuousSingularSubdivisionHomotopyComponent n) (generator ℝ _ n σ) =
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f (n+1))
      (recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) n
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ continuousSimplexVertexRealization_chain_mem_small σ hσ _

lemma continuousSingularSubdivision_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((smallContinuousSingularChainInclusion (M := M) U).f n).hom,
      (continuousSingularSubdivisionComponent n) x ∈
        LinearMap.range ((smallContinuousSingularChainInclusion (M := M) U).f n).hom := by
  simpa only [← smallChainSupport_eq_range] using
    (continuousSingularSubdivision_preserves_smallSupport (M := M) (U := U) n)

lemma continuousSingularSubdivisionHomotopy_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((smallContinuousSingularChainInclusion (M := M) U).f n).hom,
      (continuousSingularSubdivisionHomotopyComponent n) x ∈
        LinearMap.range ((smallContinuousSingularChainInclusion (M := M) U).f (n+1)).hom := by
  simpa only [← smallChainSupport_eq_range] using
    (continuousSingularSubdivisionHomotopy_preserves_smallSupport (M := M) (U := U) n)

end CodexAIGC.MixedHodge.ContinuousSingular



