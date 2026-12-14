import CodexAIGCSmallSmoothSingularSupportRange
import CodexAIGCSmoothSingularSubdivisionHomotopy

/-! Every vertex chain realized inside a cover-small simplex is small.
Consequently actual subdivision and its local-center homotopy preserve the
actual range of the native small-chain inclusion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains NativeSimplicialChainSupport
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {J : Type} {U : J → Opens M}

lemma smoothSimplexVertexRealization_coverSmall {n k : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (hσ : IsCoverSmall I U (op (SimplexCategory.mk n)) σ)
    (v : Fin (k+1) → stdSimplex ℝ (Fin (n+1))) :
    IsCoverSmall I U (op (SimplexCategory.mk k))
      ((smoothSimplexVertexRealization σ).app _ v) := by
  obtain ⟨j,hj⟩ := hσ
  let s : ExtendedSimplex (M := M) I n := σ.2.choose
  have hs : s.singularSimplex I = σ.1 := σ.2.choose_spec
  have hc : s.continuousSimplex I =
      TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ.1 :=
    (s.singularSimplex_continuous I).symm.trans
      (congrArg (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n))) hs)
  rw [smoothSimplexVertexRealization_extension σ s hs]
  refine ⟨j, fun x => ?_⟩
  change (s.barycentricPrecompose v).continuousSimplex I x ∈ U j
  rw [ExtendedSimplex.barycentricPrecompose_continuousSimplex]
  change s.continuousSimplex I (barycentricSimplexMap v x) ∈ U j
  rw [hc]
  exact hj (barycentricSimplexMap v x)

lemma smoothSimplexVertexRealization_chain_mem_small {n k : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (hσ : IsCoverSmall I U (op (SimplexCategory.mk n)) σ)
    (x : (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+1)))).X k) :
    ((SSet.chainComplexMap (smoothSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f k) x ∈ smallChainSupport I U k := by
  have hx : x ∈ chainSupport ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) k Set.univ := by
    rw [chainSupport_univ]
    trivial
  exact chainMap_preserves_support ℝ _ k (smoothSimplexVertexRealization σ)
    Set.univ {τ | IsCoverSmall I U (op (SimplexCategory.mk k)) τ}
    (fun v _ => smoothSimplexVertexRealization_coverSmall σ hσ v) x hx

lemma smoothSingularSubdivision_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport (M := M) I U n,
      (smoothSingularSubdivisionComponent I n) x ∈ smallChainSupport I U n := by
  apply linearMap_preserves_support ℝ (smoothSingularSet (M := M) I) n
    (smoothSingularSubdivisionComponent I n).hom
    {σ | IsCoverSmall I U (op (SimplexCategory.mk n)) σ}
    {σ | IsCoverSmall I U (op (SimplexCategory.mk n)) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom (smoothSingularSubdivisionComponent_generator I σ) (1 : ℝ)
  change (smoothSingularSubdivisionComponent I n) (generator ℝ _ n σ) =
    ((SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n)
      ((simplexVertexSubdivision n).f n
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ smoothSimplexVertexRealization_chain_mem_small σ hσ _

lemma smoothSingularSubdivisionHomotopy_preserves_smallSupport (n : ℕ) :
    ∀ x ∈ smallChainSupport (M := M) I U n,
      (smoothSingularSubdivisionHomotopyComponent I n) x ∈ smallChainSupport I U (n+1) := by
  apply linearMap_preserves_support ℝ (smoothSingularSet (M := M) I) n
    (smoothSingularSubdivisionHomotopyComponent I n).hom
    {σ | IsCoverSmall I U (op (SimplexCategory.mk n)) σ}
    {σ | IsCoverSmall I U (op (SimplexCategory.mk (n+1))) σ}
  intro σ hσ
  have he := ConcreteCategory.congr_hom
    (smoothSingularSubdivisionHomotopyComponent_generator I σ) (1 : ℝ)
  change (smoothSingularSubdivisionHomotopyComponent I n) (generator ℝ _ n σ) =
    ((SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f (n+1))
      (recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) n
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
          (fun i => stdSimplex.vertex i))) at he
  exact he.symm ▸ smoothSimplexVertexRealization_chain_mem_small σ hσ _

lemma smoothSingularSubdivision_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((smallSmoothSingularChainInclusion (M := M) I U).f n).hom,
      (smoothSingularSubdivisionComponent I n) x ∈
        LinearMap.range ((smallSmoothSingularChainInclusion (M := M) I U).f n).hom := by
  simpa only [← smallChainSupport_eq_range] using
    (smoothSingularSubdivision_preserves_smallSupport (M := M) (I := I) (U := U) n)

lemma smoothSingularSubdivisionHomotopy_preserves_smallRange (n : ℕ) :
    ∀ x ∈ LinearMap.range ((smallSmoothSingularChainInclusion (M := M) I U).f n).hom,
      (smoothSingularSubdivisionHomotopyComponent I n) x ∈
        LinearMap.range ((smallSmoothSingularChainInclusion (M := M) I U).f (n+1)).hom := by
  simpa only [← smallChainSupport_eq_range] using
    (smoothSingularSubdivisionHomotopy_preserves_smallSupport (M := M) (I := I) (U := U) n)

end CodexAIGC.MixedHodge.SmoothSingular
