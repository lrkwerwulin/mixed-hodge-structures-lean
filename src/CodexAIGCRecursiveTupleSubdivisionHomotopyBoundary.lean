import CodexAIGCRecursiveTupleSubdivisionHomotopyComponents

/-! The recursively constructed local-center homotopy satisfies the actual
boundary identity. The induction proves its residual is a cycle; no cycle or
homotopy identity is supplied as a terminal assumption. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E : Type}

lemma recursiveTupleSubdivisionHomotopyComponent_boundary (center : TupleCenter E)
    (n : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent center (n+1) ≫
      (tupleChain ℝ (E := E)).d (n+2) (n+1) +
      (tupleChain ℝ (E := E)).d (n+1) n ≫
        recursiveTupleSubdivisionHomotopyComponent center n =
      𝟙 _ - recursiveTupleSubdivisionComponent center (n+1) := by
  induction n with
  | zero =>
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        recursiveTupleSubdivisionComponent center 1 -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d 1 0 ≫
          recursiveTupleSubdivisionHomotopyComponent center 0
    have hz : z ≫ (tupleChain ℝ (E := E)).d 1 0 = 0 := by
      simp only [z, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_boundary]
      simp [recursiveTupleSubdivisionComponent_zero,
        recursiveTupleSubdivisionHomotopyComponent_zero]
    have hc := tupleConeLinear_on_cycle ℝ (center 1 v) 0 z hz
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc]
    rw [recursiveTupleSubdivisionHomotopyComponent_generator]
    simpa only [z, recursiveTupleSubdivisionHomotopyComponent_zero,
      comp_zero, zero_comp, sub_zero, add_zero, Category.assoc] using hc
  | succ n ih =>
    have hhd : recursiveTupleSubdivisionHomotopyComponent center (n+1) ≫
        (tupleChain ℝ (E := E)).d (n+2) (n+1) =
      (𝟙 _ - recursiveTupleSubdivisionComponent center (n+1)) -
        (tupleChain ℝ (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent center n :=
      eq_sub_of_add_eq ih
    apply SSet.chainComplex_hom_ext
    intro v
    let z := (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        recursiveTupleSubdivisionComponent center (n+2) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
          recursiveTupleSubdivisionHomotopyComponent center (n+1)
    have hz : z ≫ (tupleChain ℝ (E := E)).d (n+2) (n+1) = 0 := by
      simp only [z, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_boundary, hhd]
      simp only [Preadditive.comp_sub, Category.comp_id]
      rw [← Category.assoc ((tupleChain ℝ (E := E)).d (n+2) (n+1))
        ((tupleChain ℝ (E := E)).d (n+1) n) _,
        (tupleChain ℝ (E := E)).d_comp_d, zero_comp, comp_zero]
      abel
    have hc := tupleConeLinear_on_cycle ℝ (center (n+2) v) (n+1) z hz
    simp only [Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc]
    rw [recursiveTupleSubdivisionHomotopyComponent_generator]
    have hc' : z ≫ tupleConeLinear ℝ (center (n+2) v) (n+2) ≫
        (tupleChain ℝ (E := E)).d (n+3) (n+2) +
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChain ℝ (E := E)).d (n+2) (n+1) ≫
            recursiveTupleSubdivisionHomotopyComponent center (n+1) =
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            recursiveTupleSubdivisionComponent center (n+2) := by
      rw [hc]
      dsimp only [z]
      abel
    simpa only [z, Category.assoc] using hc'

end CodexAIGC.MixedHodge.AffineVertexChains
