import CodexAIGCRingTupleHomotopyComponents

/-! The recursively constructed local-center homotopy satisfies the actual
boundary identity. The induction proves its residual is a cycle; no cycle or
homotopy identity is supplied as a terminal assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
variable (R : Type) [Ring R] {E : Type}

lemma recursiveTupleSubdivisionHomotopyComponent_boundary (center : TupleCenter E)
    (n : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent R center (n+1) ≫
      (tupleChain R (E := E)).d (n+2) (n+1) +
      (tupleChain R (E := E)).d (n+1) n ≫
        recursiveTupleSubdivisionHomotopyComponent R center n =
      𝟙 _ - recursiveTupleSubdivisionComponent R center (n+1) := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        recursiveTupleSubdivisionComponent R center 1 -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d 1 0 ≫
          recursiveTupleSubdivisionHomotopyComponent R center 0
    have hz : z ≫ (tupleChain R (E := E)).d 1 0 = 0 := by
      simp only [z, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_boundary R]
      simp [recursiveTupleSubdivisionComponent_zero R,
        recursiveTupleSubdivisionHomotopyComponent_zero R]
    have hc := tupleConeLinear_on_cycle R (center 1 v) 0 z hz
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc]
    rw [recursiveTupleSubdivisionHomotopyComponent_generator R]
    simpa only [z, recursiveTupleSubdivisionHomotopyComponent_zero R,
      comp_zero, zero_comp, sub_zero, add_zero, Category.assoc] using hc
  | succ n ih =>
    have hhd : recursiveTupleSubdivisionHomotopyComponent R center (n+1) ≫
        (tupleChain R (E := E)).d (n+2) (n+1) =
      (𝟙 _ - recursiveTupleSubdivisionComponent R center (n+1)) -
        (tupleChain R (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent R center n :=
      eq_sub_of_add_eq ih
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        recursiveTupleSubdivisionComponent R center (n+2) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d (n+2) (n+1) ≫
          recursiveTupleSubdivisionHomotopyComponent R center (n+1)
    have hz : z ≫ (tupleChain R (E := E)).d (n+2) (n+1) = 0 := by
      simp only [z, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_boundary R, hhd]
      simp only [Preadditive.comp_sub, Category.comp_id]
      rw [← Category.assoc ((tupleChain R (E := E)).d (n+2) (n+1))
        ((tupleChain R (E := E)).d (n+1) n) _,
        (tupleChain R (E := E)).d_comp_d, zero_comp, comp_zero]
      abel
    have hc := tupleConeLinear_on_cycle R (center (n+2) v) (n+1) z hz
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc]
    rw [recursiveTupleSubdivisionHomotopyComponent_generator R]
    have hc' : z ≫ tupleConeLinear R (center (n+2) v) (n+2) ≫
        (tupleChain R (E := E)).d (n+3) (n+2) +
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (tupleChain R (E := E)).d (n+2) (n+1) ≫
            recursiveTupleSubdivisionHomotopyComponent R center (n+1) =
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            recursiveTupleSubdivisionComponent R center (n+2) := by
      rw [hc]
      dsimp only [z]
      abel
    simpa only [z, Category.assoc] using hc'

end CodexAIGC.MixedHodge.RingAffineVertexChains

