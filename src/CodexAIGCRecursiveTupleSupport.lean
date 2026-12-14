import CodexAIGCTupleChainSupport
import CodexAIGCTupleCentroidConeMesh

/-! Recursive subdivision and its genuine residual-cone homotopy preserve
vertex support whenever the chosen centers lie in that support. Convex
centroid specialization derives this condition from the actual centroid. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.AffineVertexChains
open NativeSimplicialChainSupport
variable {E : Type} (center : TupleCenter E) (A : Set E)
  (hc : ∀ n (v : Fin (n+1) → E), (∀ i, v i ∈ A) → center n v ∈ A)

include hc in
lemma recursiveTupleSubdivision_support : ∀ n x, x ∈ tupleSupport A n →
    (recursiveTupleSubdivisionComponent center n) x ∈ tupleSupport A n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    exact hx
  | succ n ih =>
    apply linearMap_preserves_support ℝ (vertexTuples E) (n+1)
      (recursiveTupleSubdivisionComponent center (n+1)).hom _ _
    intro v hv
    have he := congrArg (fun f => f.hom 1)
      (recursiveTupleSubdivisionComponent_generator_succ center n v)
    change (recursiveTupleSubdivisionComponent center (n+1))
      (generator ℝ (vertexTuples E) (n+1) v) =
      (tupleConeLinear ℝ (center (n+1) v) n)
        ((recursiveTupleSubdivisionComponent center n)
          (((tupleChain ℝ).d (n+1) n) (generator ℝ (vertexTuples E) (n+1) v))) at he
    rw [he]
    exact tupleCone_support (hc _ v hv) n _
      (ih _ (tupleBoundary_generator_support n v hv))

include hc in
lemma recursiveTupleHomotopy_support : ∀ n x, x ∈ tupleSupport A n →
    (recursiveTupleSubdivisionHomotopyComponent center n) x ∈ tupleSupport A (n+1) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simpa only [recursiveTupleSubdivisionHomotopyComponent_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply] using (tupleSupport A 1).zero_mem
  | succ n ih =>
    apply linearMap_preserves_support ℝ (vertexTuples E) (n+1)
      (recursiveTupleSubdivisionHomotopyComponent center (n+1)).hom _ _
    intro v hv
    have he := congrArg (fun f => f.hom 1)
      (recursiveTupleSubdivisionHomotopyComponent_generator center n v)
    change (recursiveTupleSubdivisionHomotopyComponent center (n+1))
      (generator ℝ (vertexTuples E) (n+1) v) =
      (tupleConeLinear ℝ (center (n+1) v) (n+1))
        (generator ℝ (vertexTuples E) (n+1) v -
          (recursiveTupleSubdivisionComponent center (n+1))
            (generator ℝ (vertexTuples E) (n+1) v) -
          (recursiveTupleSubdivisionHomotopyComponent center n)
            (((tupleChain ℝ).d (n+1) n) (generator ℝ (vertexTuples E) (n+1) v))) at he
    rw [he]
    apply tupleCone_support (hc _ v hv) (n+1)
    exact (tupleSupport A (n+1)).sub_mem
      ((tupleSupport A (n+1)).sub_mem (tupleSupport_generator _ v hv)
        (recursiveTupleSubdivision_support center A hc _ _ (tupleSupport_generator _ v hv)))
      (ih _ (tupleBoundary_generator_support n v hv))

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finiteCentroid_mem_convex {B : Set E} (hB : Convex ℝ B)
    (n : ℕ) (v : Fin (n+1) → E) (hv : ∀ i, v i ∈ B) :
    SmoothSingular.finiteVertexCentroid v ∈ B :=
  (convexHull_min (by rintro _ ⟨i,rfl⟩; exact hv i) hB)
    (SmoothSingular.finiteVertexCentroid_mem_convexHull v)

end CodexAIGC.MixedHodge.AffineVertexChains

