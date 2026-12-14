import CodexAIGCBarycentricSimplexSupport
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! A genuine Lebesgue-number argument makes every iterated face-flag
barycentric realization cover-small, uniformly over all flags at a fixed
subdivision depth. This is geometric support control, not a chain QI. -/
noncomputable section
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {M κ : Type*} [TopologicalSpace M]

theorem exists_faceFlag_cover_small {n : ℕ}
    (f : stdSimplex ℝ (Fin (n+1)) → M) (hf : Continuous f)
    (U : κ → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, f x ∈ U i) :
    ∃ k : ℕ, ∀ F : ℕ → FiniteFaceFlag n, ∃ i : κ,
      range (f ∘ barycentricSimplexMap
        (iteratedSimplexFaceFlagVertices (fun j => stdSimplex.vertex j) F k)) ⊆ U i := by
  have hcov : (univ : Set (stdSimplex ℝ (Fin (n+1)))) ⊆ ⋃ i, f ⁻¹' U i := by
    intro x _
    obtain ⟨i,hi⟩ := hcover x
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨δ,hδ,hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (hU i).preimage hf) hcov
  obtain ⟨k,hk⟩ := exists_uniform_simplexFaceFlag_mesh_bound
    (fun j : Fin (n+1) => stdSimplex.vertex j) δ hδ
  refine ⟨k,fun F => ?_⟩
  let w := iteratedSimplexFaceFlagVertices (fun j => stdSimplex.vertex j) F k
  let p := barycentricSimplexMap w (stdSimplex.vertex (0 : Fin (n+1)))
  obtain ⟨i,hi⟩ := hLeb p (mem_univ p)
  refine ⟨i,?_⟩
  rintro _ ⟨x,rfl⟩
  apply hi
  exact lt_of_le_of_lt
    (barycentricSimplexMap_distance w x (stdSimplex.vertex (0 : Fin (n+1)))) (hk F)

end CodexAIGC.MixedHodge.SmoothSingular
