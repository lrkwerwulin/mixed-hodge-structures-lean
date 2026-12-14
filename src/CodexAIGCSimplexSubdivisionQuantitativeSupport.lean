import CodexAIGCStandardSimplexVertexRetraction
import CodexAIGCTupleSubdivisionQuantitativeSupport

/-! Actual standard-simplex native subdivision inherits the genuine ambient
quantitative support theorem. An explicit vertex retraction is identity on
all vertices in the proved source convex hull, so no normed vector structure
is imposed on the standard-simplex subtype. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Set Metric
namespace CodexAIGC.MixedHodge.AffineVertexChains
open NativeSimplicialChainSupport SmoothSingular

def simplexMeshSupport {d n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1)))
    (k : ℕ) (b : ℝ) :
    Submodule ℝ ((tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X k) :=
  chainSupport ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) k
    {w | (∀ i, (w i : Fin (d+1) → ℝ) ∈
      convexHull ℝ (range (fun j => (v j : Fin (d+1) → ℝ)))) ∧
      diam (range (fun i => (w i : Fin (d+1) → ℝ))) ≤ b}

lemma simplexAmbientVertexRetraction_mesh {d n : ℕ}
    (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1))) (k : ℕ) (b : ℝ) :
    ∀ x ∈ meshSupport (fun j => (v j : Fin (d+1) → ℝ)) k b,
      ((tupleChainMap ℝ (simplexAmbientVertexRetraction d)).f k) x ∈
        simplexMeshSupport v k b := by
  apply chainMap_preserves_support ℝ (vertexTuples (Fin (d+1) → ℝ)) k
    (tupleSimplicialMap (simplexAmbientVertexRetraction d))
    (meshPredicate (fun j => (v j : Fin (d+1) → ℝ)) k b) _
  intro w hw
  have hm : ∀ i, w i ∈ stdSimplex ℝ (Fin (d+1)) := by
    intro i
    exact (convexHull_min (by rintro _ ⟨j,rfl⟩; exact (v j).2)
      (convex_stdSimplex ℝ (Fin (d+1)))) (hw.1 i)
  have he : (fun i => (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ)) = w := by
    funext i
    exact simplexAmbientVertexRetraction_val d (w i) (hm i)
  change (∀ i, (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ) ∈
    convexHull ℝ (range (fun j => (v j : Fin (d+1) → ℝ)))) ∧
      diam (range (fun i =>
        (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ))) ≤ b
  refine ⟨fun i => ?_, ?_⟩
  · rw [simplexAmbientVertexRetraction_val d (w i) (hm i)]
    exact hw.1 i
  · rw [he]
    exact hw.2

lemma simplexVertexSubdivision_via_ambient (d : ℕ) :
    simplexVertexSubdivision d =
      tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ)) ≫
        (tupleSubdivision : tupleChain ℝ (E := Fin (d+1) → ℝ) ⟶ _) ≫
          tupleChainMap ℝ (simplexAmbientVertexRetraction d) := by
  calc
    simplexVertexSubdivision d = simplexVertexSubdivision d ≫
      (tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ)) ≫
        tupleChainMap ℝ (simplexAmbientVertexRetraction d)) := by
          rw [simplexAmbientVertexChain_retraction,Category.comp_id]
    _ = _ := by
      rw [←Category.assoc,simplexVertexSubdivision_ambient_naturality]
      exact Category.assoc _ _ _

lemma simplexVertexSubdivision_generator_mesh {d n : ℕ}
    (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1))) :
    ((simplexVertexSubdivision d).f n)
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v) ∈
      simplexMeshSupport v n
        (meshRatio n * diam (range (fun i => (v i : Fin (d+1) → ℝ)))) := by
  have he := congrArg (fun f => (f.f n).hom
    (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v))
      (simplexVertexSubdivision_via_ambient d)
  change ((simplexVertexSubdivision d).f n)
      (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v) =
    ((tupleChainMap ℝ (simplexAmbientVertexRetraction d)).f n)
      ((tupleSubdivisionComponent n)
        (((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
          (Fin (d+1) → ℝ))).f n)
            (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v))) at he
  have hg := ConcreteCategory.congr_hom
    (tupleChainMap_generator ℝ
      (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ)) n v) (1 : ℝ)
  change ((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
      (Fin (d+1) → ℝ))).f n)
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v) =
      generator ℝ (vertexTuples (Fin (d+1) → ℝ)) n
        (fun i => (v i : Fin (d+1) → ℝ)) at hg
  rw [hg] at he
  rw [he]
  exact simplexAmbientVertexRetraction_mesh v n _ _
    (tupleSubdivision_generator_mesh n (fun i => (v i : Fin (d+1) → ℝ)))

end CodexAIGC.MixedHodge.AffineVertexChains
