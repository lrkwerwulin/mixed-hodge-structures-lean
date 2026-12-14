import CodexAIGCAffineVertexConeBoundary
import CodexAIGCFiniteSimplexCentroidDiameter

/-! Genuine recursive native subdivision from specified centers. The
operator first subdivides the boundary and cones it at that center; its
actual affine specialization uses the proved finite-vertex centroid.
Boundary compatibility is a separate proof, not an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E : Type}

abbrev TupleCenter (E : Type) := ∀ n : ℕ, (Fin (n+1) → E) → E

def recursiveTupleSubdivisionComponent (center : TupleCenter E) : ∀ n : ℕ,
    (tupleChain ℝ (E := E)).X n ⟶ (tupleChain ℝ (E := E)).X n
  | 0 => 𝟙 _
  | n+1 => ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) (n+1)).desc
      (Cofan.mk _ (fun v =>
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent center n ≫
            tupleConeLinear ℝ (center (n+1) v) n))

lemma recursiveTupleSubdivisionComponent_zero (center : TupleCenter E) :
    recursiveTupleSubdivisionComponent center 0 = 𝟙 _ := rfl

lemma recursiveTupleSubdivisionComponent_generator_succ (center : TupleCenter E)
    (n : ℕ) (v : Fin (n+2) → E) :
    (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
      recursiveTupleSubdivisionComponent center (n+1) =
    (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
      (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent center n ≫
        tupleConeLinear ℝ (center (n+1) v) n := by
  exact ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) (n+1)).fac
    (Cofan.mk _ (fun w =>
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) w ≫
        (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent center n ≫
          tupleConeLinear ℝ (center (n+1) w) n)) ⟨v⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tupleSubdivisionComponent (n : ℕ) :
    (tupleChain ℝ (E := E)).X n ⟶ (tupleChain ℝ (E := E)).X n :=
  recursiveTupleSubdivisionComponent (fun _ v => SmoothSingular.finiteVertexCentroid v) n

end CodexAIGC.MixedHodge.AffineVertexChains
