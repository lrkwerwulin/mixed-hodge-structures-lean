import CodexAIGCRingTupleSubdivisionComponents
import CodexAIGCTupleConeCycles

/-! The genuine recursive operator commutes with every native boundary.
The proof uses the proved cone identities, the actual augmentation and
native d squared, rather than an assumed chain-map compatibility condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
variable (R : Type) [Ring R] {E : Type}

lemma recursiveTupleSubdivisionComponent_boundary (center : TupleCenter E) (n : ℕ) :
    recursiveTupleSubdivisionComponent R center (n+1) ≫ (tupleChain R (E := E)).d (n+1) n =
      (tupleChain R (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent R center n := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    have hz : ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d 1 0) ≫ tupleAugmentation R (E := E) = 0 := by
      rw [Category.assoc,tupleAugmentation_boundary,comp_zero]
    have h := tupleConeLinear_on_augmented_cycle R (center 1 v)
      ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d 1 0) hz
    simp only [← Category.assoc]
    rw [recursiveTupleSubdivisionComponent_generator_succ R,
      recursiveTupleSubdivisionComponent_zero R]
    simpa only [Category.assoc,Category.comp_id,Category.id_comp] using h
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
      (tupleChain R (E := E)).d (n+2) (n+1) ≫
        recursiveTupleSubdivisionComponent R center (n+1)
    have hz : z ≫ (tupleChain R (E := E)).d (n+1) n = 0 := by
      calc
        _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            (tupleChain R (E := E)).d (n+2) (n+1) ≫
              (recursiveTupleSubdivisionComponent R center (n+1) ≫
                (tupleChain R (E := E)).d (n+1) n) := by simp only [z,Category.assoc]
        _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            (tupleChain R (E := E)).d (n+2) (n+1) ≫
              ((tupleChain R (E := E)).d (n+1) n ≫
                recursiveTupleSubdivisionComponent R center n) := by rw [ih]
        _ = ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            ((tupleChain R (E := E)).d (n+2) (n+1) ≫
              (tupleChain R (E := E)).d (n+1) n)) ≫
                recursiveTupleSubdivisionComponent R center n := by simp only [Category.assoc]
        _ = 0 := by rw [(tupleChain R (E := E)).d_comp_d,comp_zero,zero_comp]
    have h := tupleConeLinear_on_cycle R (center (n+2) v) n z hz
    simp only [← Category.assoc]
    rw [recursiveTupleSubdivisionComponent_generator_succ R]
    simpa only [z,Category.assoc] using h

def recursiveTupleSubdivision (center : TupleCenter E) :
    tupleChain R (E := E) ⟶ tupleChain R (E := E) :=
  ChainComplex.ofHom (recursiveTupleSubdivisionComponent R center)
    (recursiveTupleSubdivisionComponent_boundary R center)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tupleSubdivision : tupleChain R (E := E) ⟶ tupleChain R (E := E) :=
  recursiveTupleSubdivision R (fun _ v => SmoothSingular.finiteVertexCentroid v)

end CodexAIGC.MixedHodge.RingAffineVertexChains

