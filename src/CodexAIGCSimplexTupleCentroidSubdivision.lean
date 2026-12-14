import CodexAIGCRecursiveTupleSubdivisionChainMap
import CodexAIGCSimplexVertexSmoothRealization
import CodexAIGCBarycentricSimplexSupport

/-! Genuine centroid centers on a standard simplex, with affine naturality.
The corresponding native recursive subdivision is an actual specialization
of the constructed recursive operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped BigOperators
open CategoryTheory
namespace CodexAIGC.MixedHodge.AffineVertexChains
open SmoothSingular

def simplexTupleCenter (d : ℕ) : TupleCenter (stdSimplex ℝ (Fin (d+1))) :=
  fun k v => ⟨finiteVertexCentroid (fun i => (v i : Fin (d+1) → ℝ)), by
    have heq : Finset.univ.centerMass (fun _ : Fin (k+1) => (1 : ℝ))
        (fun i => (v i : Fin (d+1) → ℝ)) =
          finiteVertexCentroid (fun i => (v i : Fin (d+1) → ℝ)) := by
      simp [finiteVertexCentroid,Finset.centerMass]
    rw [← heq]
    exact (convex_stdSimplex ℝ (Fin (d+1))).centerMass_mem
      (fun _ _ => zero_le_one) (by simp; positivity) (fun i _ => (v i).2)⟩

lemma simplexTupleCenter_affine {k m n : ℕ}
    (w : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (v : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    barycentricSimplexMap w (simplexTupleCenter m k v) =
      simplexTupleCenter n k (barycentricSimplexMap w ∘ v) := by
  apply Subtype.ext
  change barycentricAmbientMap w (finiteVertexCentroid
      (fun i => (v i : Fin (m+1) → ℝ))) =
    finiteVertexCentroid (fun i => barycentricAmbientMap w (v i))
  simp [finiteVertexCentroid]

def simplexVertexSubdivision (d : ℕ) :
    tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1))) ⟶
      tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1))) :=
  recursiveTupleSubdivision (simplexTupleCenter d)

end CodexAIGC.MixedHodge.AffineVertexChains
