import CodexAIGCSubdivisionIterateTransport
import CodexAIGCBarycentricCoverScale
import CodexAIGCSmoothSubdivisionPreservesSmallChains

/-! Every actual smooth singular chain becomes cover-small after sufficiently
many genuine subdivisions. A compact-source Lebesgue scale and the proved
native iterative mesh estimate establish the generator statement; actual
native generation and finite-span algebra establish the full chain claim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite Set Metric TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains NativeSimplicialChainSupport
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {J : Type}

lemma exists_subdivision_mesh_scale (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (δ : ℝ) (hδ : 0 < δ) : ∃ k : ℕ, (meshRatio n)^k * D < δ := by
  have hq : meshRatio n < 1 := by
    unfold meshRatio
    apply (div_lt_one (by positivity)).mpr
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (div_pos hδ (by positivity : 0 < D+1)) hq
  refine ⟨k,?_⟩
  have hp : 0 ≤ (meshRatio n)^k := by unfold meshRatio; positivity
  calc
    (meshRatio n)^k * D ≤ (meshRatio n)^k * (D+1) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    _ < (δ/(D+1)) * (D+1) := mul_lt_mul_of_pos_right hk (by positivity)
    _ = δ := div_mul_cancel₀ δ (by positivity)

lemma smoothSingularSubdivision_generator_eventually_small {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ k : ℕ, iteratedSmoothSingularSubdivision I n k
        (generator ℝ (smoothSingularSet (M := M) I) n σ) ∈ smallChainSupport I U n := by
  obtain ⟨δ,hδ,hδv⟩ := exists_smoothSimplex_barycentric_cover_scale σ U hcover
  let v : Fin (n+1) → stdSimplex ℝ (Fin (n+1)) := fun i => stdSimplex.vertex i
  let D := diam (range (fun i => (v i : Fin (n+1) → ℝ)))
  obtain ⟨k,hk⟩ := exists_subdivision_mesh_scale n D diam_nonneg δ hδ
  let x := generator ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n v
  have hx := iteratedSimplexVertexSubdivision_generator_mesh k v
  have hm : ((SSet.chainComplexMap (smoothSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f n) (iteratedSimplexVertexSubdivision n n k x) ∈
        smallChainSupport I U n := by
    apply chainMap_preserves_support ℝ (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
      (smoothSimplexVertexRealization σ)
      {w | (∀ i, (w i : Fin (n+1) → ℝ) ∈
        convexHull ℝ (range (fun j => (v j : Fin (n+1) → ℝ)))) ∧
        diam (range (fun i => (w i : Fin (n+1) → ℝ))) ≤ (meshRatio n)^k * D}
      {τ | IsCoverSmall I U (op (SimplexCategory.mk n)) τ}
    · intro w hw
      exact hδv n w (lt_of_le_of_lt hw.2 hk)
    · exact hx
  have hn := smoothSubdivisionIterate_realization σ n k x
  have hg := ConcreteCategory.congr_hom (smoothSimplexVertexRealization_generator σ) (1 : ℝ)
  change ((SSet.chainComplexMap (smoothSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f n) x =
    generator ℝ (smoothSingularSet (M := M) I) n σ at hg
  rw [hg] at hn
  exact ⟨k,hn ▸ hm⟩

lemma smoothSingularSubdivision_eventually_small (I : ModelWithCorners ℝ E H)
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (smoothSingularChainComplex (M := M) I).X n) :
    ∃ k : ℕ, iteratedSmoothSingularSubdivision I n k x ∈ smallChainSupport I U n := by
  apply GeneratorEventualSubspace.eventual_of_generators
    (smoothSingularSubdivisionComponent I n).hom (smallChainSupport I U n)
    (smoothSingularSubdivision_preserves_smallSupport (I := I) (U := U) n)
    (NativeSimplicialChainGenerators.generators (smoothSingularSet (M := M) I) ℝ n)
    (NativeSimplicialChainGenerators.generators_span_top (smoothSingularSet (M := M) I) ℝ n)
  rintro _ ⟨σ,rfl⟩
  exact smoothSingularSubdivision_generator_eventually_small σ U hcover

lemma smoothSingularSubdivision_eventually_smallRange (I : ModelWithCorners ℝ E H)
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (smoothSingularChainComplex (M := M) I).X n) :
    ∃ k : ℕ, iteratedSmoothSingularSubdivision I n k x ∈
      LinearMap.range ((smallSmoothSingularChainInclusion I U).f n).hom := by
  simpa only [←smallChainSupport_eq_range] using
    (smoothSingularSubdivision_eventually_small I U hcover n x)

end CodexAIGC.MixedHodge.SmoothSingular
