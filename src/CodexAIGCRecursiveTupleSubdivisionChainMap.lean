import CodexAIGCRecursiveTupleSubdivisionComponents
import CodexAIGCTupleConeCycles

/-! The genuine recursive operator commutes with every native boundary.
The proof uses the proved cone identities, the actual augmentation and
native d squared, rather than an assumed chain-map compatibility condition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E : Type}

lemma recursiveTupleSubdivisionComponent_boundary (center : TupleCenter E) (n : ℕ) :
    recursiveTupleSubdivisionComponent center (n+1) ≫ (tupleChain ℝ (E := E)).d (n+1) n =
      (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent center n := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    have hz : ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d 1 0) ≫ tupleAugmentation ℝ (E := E) = 0 := by
      rw [Category.assoc,tupleAugmentation_boundary,comp_zero]
    have h := tupleConeLinear_on_augmented_cycle ℝ (center 1 v)
      ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d 1 0) hz
    simp only [← Category.assoc]
    rw [recursiveTupleSubdivisionComponent_generator_succ,
      recursiveTupleSubdivisionComponent_zero]
    simpa only [Category.assoc,Category.comp_id,Category.id_comp] using h
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
      (tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
        recursiveTupleSubdivisionComponent center (n+1)
    have hz : z ≫ (tupleChain ℝ (E := E)).d (n+1) n = 0 := by
      calc
        _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            (tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
              (recursiveTupleSubdivisionComponent center (n+1) ≫
                (tupleChain ℝ (E := E)).d (n+1) n) := by simp only [z,Category.assoc]
        _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            (tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
              ((tupleChain ℝ (E := E)).d (n+1) n ≫
                recursiveTupleSubdivisionComponent center n) := by rw [ih]
        _ = ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            ((tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
              (tupleChain ℝ (E := E)).d (n+1) n)) ≫
                recursiveTupleSubdivisionComponent center n := by simp only [Category.assoc]
        _ = 0 := by rw [(tupleChain ℝ (E := E)).d_comp_d,comp_zero,zero_comp]
    have h := tupleConeLinear_on_cycle ℝ (center (n+2) v) n z hz
    simp only [← Category.assoc]
    rw [recursiveTupleSubdivisionComponent_generator_succ]
    simpa only [z,Category.assoc] using h

def recursiveTupleSubdivision (center : TupleCenter E) :
    tupleChain ℝ (E := E) ⟶ tupleChain ℝ (E := E) :=
  ChainComplex.ofHom (recursiveTupleSubdivisionComponent center)
    (recursiveTupleSubdivisionComponent_boundary center)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def tupleSubdivision : tupleChain ℝ (E := E) ⟶ tupleChain ℝ (E := E) :=
  recursiveTupleSubdivision (fun _ v => SmoothSingular.finiteVertexCentroid v)

end CodexAIGC.MixedHodge.AffineVertexChains
