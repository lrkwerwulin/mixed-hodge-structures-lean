import CodexAIGCRingContinuousSmallSupportRange
import CodexAIGCRingContinuousSubdivisionHomotopy
import CodexAIGCContinuousSubdivisionPreservesSmallChains

/-! Every vertex chain realized inside a cover-small simplex is small.
Consequently actual subdivision and its local-center homotopy preserve the
actual range of the native small-chain inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular NativeSimplicialChainSupport
open ContinuousSingular RingAffineVertexChains
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] {J : Type} {U : J → Opens M}

lemma continuousSimplexVertexRealization_chain_mem_small {n k : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (hσ :IsCoverSmall U (op (SimplexCategory.mk n)) σ)
    (x : (tupleChain R (E := stdSimplex ℝ (Fin (n+1)))).X k) :
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of R R)).f k) x ∈ smallChainSupport R U k := by
  have hx : x ∈ chainSupport R (vertexTuples (stdSimplex ℝ (Fin (n+1)))) k Set.univ := by
    rw [chainSupport_univ]
    trivial
  exact chainMap_preserves_support R _ k (continuousSimplexVertexRealization σ)
    Set.univ {τ |IsCoverSmall U (op (SimplexCategory.mk k)) τ}
    (fun v _ => continuousSimplexVertexRealization_coverSmall σ hσ v) x hx

lemma continuousSingularSubdivision_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport R (M := M) U n,
      (continuousSingularSubdivisionComponent R n) x ∈ smallChainSupport R U n := by
  apply linearMap_preserves_support R (TopCat.toSSet.obj (TopCat.of M)) n
    (continuousSingularSubdivisionComponent R n).hom
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom (continuousSingularSubdivisionComponent_generator R σ) (1 : R)
  change (continuousSingularSubdivisionComponent R n) (generator R _ n σ) =
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f n)
      ((simplexVertexSubdivision R n).f n
        (generator R (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ continuousSimplexVertexRealization_chain_mem_small R σ hσ _

lemma continuousSingularSubdivisionHomotopy_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport R (M := M) U n,
      (continuousSingularSubdivisionHomotopyComponent R n) x ∈ smallChainSupport R U (n+1) := by
  apply linearMap_preserves_support R (TopCat.toSSet.obj (TopCat.of M)) n
    (continuousSingularSubdivisionHomotopyComponent R n).hom
    {σ |IsCoverSmall U (op (SimplexCategory.mk n)) σ}
    {σ |IsCoverSmall U (op (SimplexCategory.mk (n+1))) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom
    (continuousSingularSubdivisionHomotopyComponent_generator R σ) (1 : R)
  change (continuousSingularSubdivisionHomotopyComponent R n) (generator R _ n σ) =
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f (n+1))
      (recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter n) n
        (generator R (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ continuousSimplexVertexRealization_chain_mem_small R σ hσ _

lemma continuousSingularSubdivision_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((coefficientSmallContinuousInclusion R (M := M) U).f n).hom,
      (continuousSingularSubdivisionComponent R n) x ∈
        LinearMap.range ((coefficientSmallContinuousInclusion R (M := M) U).f n).hom := by
  simpa only [← smallChainSupport_eq_range R] using
    (continuousSingularSubdivision_preserves_smallSupport R (M := M) (U := U) n)

lemma continuousSingularSubdivisionHomotopy_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((coefficientSmallContinuousInclusion R (M := M) U).f n).hom,
      (continuousSingularSubdivisionHomotopyComponent R n) x ∈
        LinearMap.range ((coefficientSmallContinuousInclusion R (M := M) U).f (n+1)).hom := by
  simpa only [← smallChainSupport_eq_range R] using
    (continuousSingularSubdivisionHomotopy_preserves_smallSupport R (M := M) (U := U) n)

end CodexAIGC.MixedHodge.RingContinuousSingular



