import CodexAIGCSmoothSubdivisionEventuallySmall
import CodexAIGCContinuousSubdivisionIterateTransport
import CodexAIGCBarycentricCoverScale
import CodexAIGCContinuousSubdivisionPreservesSmallChains

/-! Every actual continuous singular chain becomes cover-small after sufficiently
many genuine subdivisions. A compact-source Lebesgue scale and the proved
native iterative mesh estimate establish the generator statement; actual
native generation and finite-span algebra establish the full chain claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite Set Metric TopologicalSpace
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular NativeSimplicialChainSupport
variable {M : Type} [TopologicalSpace M] {J : Type}

lemma exists_continuousSimplex_barycentric_cover_scale {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
      (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))),
      diam (range (fun i => (v i : Fin (n+1) → ℝ))) < δ →
        IsCoverSmall U (op (SimplexCategory.mk m))
          ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) := by
  let f := TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ
  obtain ⟨δ,hδ,hδv⟩ := SmoothSingular.exists_barycentric_cover_scale f f.continuous
    (fun j => (U j : Set M)) (fun j => (U j).isOpen) (fun x => hcover (f x))
  refine ⟨δ,hδ,fun m v hv => ?_⟩
  obtain ⟨j,hj⟩ := hδv m v hv
  refine ⟨j,fun x => ?_⟩
  change f (barycentricSimplexMap v x) ∈ U j
  exact hj ⟨x,rfl⟩

lemma continuousSingularSubdivision_generator_eventually_small {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision n k
        (generator ℝ (TopCat.toSSet.obj (TopCat.of M)) n σ) ∈ smallChainSupport U n := by
  obtain ⟨δ,hδ,hδv⟩ := exists_continuousSimplex_barycentric_cover_scale σ U hcover
  let v : Fin (n+1) → stdSimplex ℝ (Fin (n+1)) := fun i => stdSimplex.vertex i
  let D := diam (range (fun i => (v i : Fin (n+1) → ℝ)))
  obtain ⟨k,hk⟩ := SmoothSingular.exists_subdivision_mesh_scale n D diam_nonneg δ hδ
  let x := generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n v
  have hx := iteratedSimplexVertexSubdivision_generator_mesh k v
  have hm : ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f n) (iteratedSimplexVertexSubdivision n n k x) ∈
        smallChainSupport U n := by
    apply chainMap_preserves_support ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
      (continuousSimplexVertexRealization σ)
      {w | (∀ i, (w i : Fin (n+1) → ℝ) ∈
        convexHull ℝ (range (fun j => (v j : Fin (n+1) → ℝ)))) ∧
        diam (range (fun i => (w i : Fin (n+1) → ℝ))) ≤ (meshRatio n)^k * D}
      {τ |IsCoverSmall U (op (SimplexCategory.mk n)) τ}
    · intro w hw
      exact hδv n w (lt_of_le_of_lt hw.2 hk)
    · exact hx
  have hn := continuousSubdivisionIterate_realization σ n k x
  have hg := ConcreteCategory.congr_hom (continuousSimplexVertexRealization_generator σ) (1 : ℝ)
  change ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f n) x =
    generator ℝ (TopCat.toSSet.obj (TopCat.of M)) n σ at hg
  rw [hg] at hn
  exact ⟨k,hn ▸ hm⟩

lemma continuousSingularSubdivision_eventually_small
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (continuousSingularChainComplex (M := M)).X n) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision n k x ∈ smallChainSupport U n := by
  apply GeneratorEventualSubspace.eventual_of_generators
    (continuousSingularSubdivisionComponent n).hom (smallChainSupport U n)
    (continuousSingularSubdivision_preserves_smallSupport (U := U) n)
    (NativeSimplicialChainGenerators.generators (TopCat.toSSet.obj (TopCat.of M)) ℝ n)
    (NativeSimplicialChainGenerators.generators_span_top (TopCat.toSSet.obj (TopCat.of M)) ℝ n)
  rintro _ ⟨σ,rfl⟩
  exact continuousSingularSubdivision_generator_eventually_small σ U hcover

lemma continuousSingularSubdivision_eventually_smallRange
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (continuousSingularChainComplex (M := M)).X n) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision n k x ∈
      LinearMap.range ((smallContinuousSingularChainInclusion U).f n).hom := by
  simpa only [←smallChainSupport_eq_range] using
    (continuousSingularSubdivision_eventually_small U hcover n x)

end CodexAIGC.MixedHodge.ContinuousSingular



