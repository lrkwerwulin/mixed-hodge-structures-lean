import CodexAIGCRingTupleSubdivisionChainMap
import CodexAIGCSimplexTupleCentroidSubdivision
noncomputable section
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
open CategoryTheory
variable (R : Type) [Ring R]
def simplexVertexSubdivision (d : ℕ) :
    tupleChain R (E := stdSimplex ℝ (Fin (d+1))) ⟶
      tupleChain R (E := stdSimplex ℝ (Fin (d+1))) :=
  recursiveTupleSubdivision R (simplexTupleCenter d)
end CodexAIGC.MixedHodge.RingAffineVertexChains
