import CodexAIGCRecursiveTupleSubdivisionChainMap

/-! Recursive local-center homotopy components on genuine tuple chains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E : Type}

def recursiveTupleSubdivisionHomotopyComponent (center : TupleCenter E) : ∀ n : ℕ,
    (tupleChain ℝ (E := E)).X n ⟶ (tupleChain ℝ (E := E)).X (n+1)
  | 0 => 0
  | n+1 => ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) (n+1)).desc
      (Cofan.mk _ (fun v =>
        ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            recursiveTupleSubdivisionComponent center (n+1) -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
            (tupleChain ℝ (E := E)).d (n+1) n ≫
              recursiveTupleSubdivisionHomotopyComponent center n) ≫
            tupleConeLinear ℝ (center (n+1) v) (n+1)))

lemma recursiveTupleSubdivisionHomotopyComponent_zero (center : TupleCenter E) :
    recursiveTupleSubdivisionHomotopyComponent center 0 = 0 := rfl

lemma recursiveTupleSubdivisionHomotopyComponent_generator (center : TupleCenter E)
    (n : ℕ) (v : Fin (n+2) → E) :
    (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
      recursiveTupleSubdivisionHomotopyComponent center (n+1) =
    ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        recursiveTupleSubdivisionComponent center (n+1) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent center n) ≫
        tupleConeLinear ℝ (center (n+1) v) (n+1) := by
  exact ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) (n+1)).fac
    (Cofan.mk _ (fun w =>
      ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) w -
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) w ≫
          recursiveTupleSubdivisionComponent center (n+1) -
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) w ≫
          (tupleChain ℝ (E := E)).d (n+1) n ≫
            recursiveTupleSubdivisionHomotopyComponent center n) ≫
          tupleConeLinear ℝ (center (n+1) w) (n+1))) ⟨v⟩

end CodexAIGC.MixedHodge.AffineVertexChains
