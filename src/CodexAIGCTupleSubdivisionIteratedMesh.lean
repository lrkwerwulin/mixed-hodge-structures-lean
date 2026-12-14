import CodexAIGCTupleSubdivisionQuantitativeSupport
import CodexAIGCGeneratorEventualSubspace

/-! Same-degree iterated native centroid subdivision has genuine geometric
support bound q_n^k. This derives each step from the proved generator bound
and span linearity, without an iterated mesh hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set Metric
namespace CodexAIGC.MixedHodge.AffineVertexChains
open NativeSimplicialChainSupport
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma subdivision_meshSupport_step {d : ℕ} (v : Fin (d+1) → E)
    (n : ℕ) (b : ℝ) :
    ∀ x ∈ meshSupport v n b,
      (tupleSubdivisionComponent n) x ∈ meshSupport v n (meshRatio n * b) := by
  apply linearMap_preserves_support ℝ (vertexTuples E) n
    (tupleSubdivisionComponent n).hom _ _
  intro w hw
  apply chainSupport_mono ℝ (vertexTuples E) n _ (tupleSubdivision_generator_mesh n w)
  intro z hz
  refine ⟨fun i => ?_, ?_⟩
  · apply convexHull_min (s := range w) (t := convexHull ℝ (range v))
      (by rintro _ ⟨j,rfl⟩; exact hw.1 j) (convex_convexHull ℝ _) (hz.1 i)
  · have hq : 0 ≤ meshRatio n := by unfold meshRatio; positivity
    exact hz.2.trans (mul_le_mul_of_nonneg_left hw.2 hq)

def iteratedTupleSubdivision (n k : ℕ) :
    (tupleChain ℝ (E := E)).X n →ₗ[ℝ] (tupleChain ℝ (E := E)).X n :=
  GeneratorEventualSubspace.iterate (tupleSubdivisionComponent n).hom k

lemma iteratedTupleSubdivision_generator_mesh (n k : ℕ) (v : Fin (n+1) → E) :
    iteratedTupleSubdivision n k (generator ℝ (vertexTuples E) n v) ∈
      meshSupport v n ((meshRatio n)^k * diam (range v)) := by
  induction k with
  | zero =>
    apply generator_mem
    refine ⟨fun i => subset_convexHull ℝ _ (mem_range_self i), ?_⟩
    simp only [pow_zero, one_mul, le_refl]
  | succ k ih =>
    change (tupleSubdivisionComponent n)
      (iteratedTupleSubdivision n k (generator ℝ (vertexTuples E) n v)) ∈ _
    have hs := subdivision_meshSupport_step v n
      ((meshRatio n)^k * diam (range v)) _ ih
    simpa only [pow_succ', mul_assoc] using hs

end CodexAIGC.MixedHodge.AffineVertexChains
