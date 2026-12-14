import CodexAIGCFaceFlagLebesgueSmallSupport
import CodexAIGCSimplexVertexSmoothRealization
import CodexAIGCSmallSmoothSingularSimplicialSet

/-! A single genuine Lebesgue scale works for all barycentric vertex tuples,
without a face-flag enumeration. This prepares the application to actual
native subdivision support; it does not assume a small-chain comparison. -/
noncomputable section
open scoped Manifold ContDiff
open Set Metric CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular

lemma exists_barycentric_cover_scale {M κ : Type*} [TopologicalSpace M] {n : ℕ}
    (f : stdSimplex ℝ (Fin (n+1)) → M) (hf : Continuous f)
    (U : κ → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, f x ∈ U i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
      (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))),
      diam (range (fun i => (v i : Fin (n+1) → ℝ))) < δ →
        ∃ i : κ, range (f ∘ barycentricSimplexMap v) ⊆ U i := by
  have hcov : (univ : Set (stdSimplex ℝ (Fin (n+1)))) ⊆ ⋃ i, f ⁻¹' U i := by
    intro x _
    obtain ⟨i,hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (hU i).preimage hf) hcov
  refine ⟨δ,hδ,fun m v hv => ?_⟩
  let p := barycentricSimplexMap v (stdSimplex.vertex (0 : Fin (m+1)))
  obtain ⟨i,hi⟩ := hLeb p (mem_univ p)
  refine ⟨i,?_⟩
  rintro _ ⟨x,rfl⟩
  apply hi
  exact lt_of_le_of_lt
    (barycentricSimplexMap_distance v x (stdSimplex.vertex (0 : Fin (m+1)))) hv

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} {J : Type}

lemma exists_smoothSimplex_barycentric_cover_scale {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
      (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))),
      diam (range (fun i => (v i : Fin (n+1) → ℝ))) < δ →
        IsCoverSmall I U (op (SimplexCategory.mk m))
          ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) := by
  obtain ⟨δ,hδ,hδv⟩ := exists_barycentric_cover_scale
    (σ.2.choose.continuousSimplex I) (σ.2.choose.continuousSimplex I).continuous
    (fun j => (U j : Set M)) (fun j => (U j).isOpen)
    (fun x => hcover ((σ.2.choose.continuousSimplex I) x))
  refine ⟨δ,hδ,fun m v hv => ?_⟩
  obtain ⟨j,hj⟩ := hδv m v hv
  refine ⟨j,fun x => ?_⟩
  change (σ.2.choose.barycentricPrecompose v).continuousSimplex I x ∈ U j
  rw [ExtendedSimplex.barycentricPrecompose_continuousSimplex]
  exact hj ⟨x,rfl⟩

end CodexAIGC.MixedHodge.SmoothSingular
