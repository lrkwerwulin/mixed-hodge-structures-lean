import CodexAIGCRingTupleSubdivisionChainMap

/-! Recursive local-center homotopy components on genuine tuple chains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
variable (R : Type) [Ring R] {E : Type}

def recursiveTupleSubdivisionHomotopyComponent (center : TupleCenter E) : ∀ n : ℕ,
    (tupleChain R (E := E)).X n ⟶ (tupleChain R (E := E)).X (n+1)
  | 0 => 0
  | n+1 => ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of R R) (n+1)).desc
      (Cofan.mk _ (fun v =>
        ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            recursiveTupleSubdivisionComponent R center (n+1) -
          (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
            (tupleChain R (E := E)).d (n+1) n ≫
              recursiveTupleSubdivisionHomotopyComponent center n) ≫
            tupleConeLinear R (center (n+1) v) (n+1)))

lemma recursiveTupleSubdivisionHomotopyComponent_zero (center : TupleCenter E) :
    recursiveTupleSubdivisionHomotopyComponent R center 0 = 0 := rfl

lemma recursiveTupleSubdivisionHomotopyComponent_generator (center : TupleCenter E)
    (n : ℕ) (v : Fin (n+2) → E) :
    (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
      recursiveTupleSubdivisionHomotopyComponent R center (n+1) =
    ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        recursiveTupleSubdivisionComponent R center (n+1) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent R center n) ≫
        tupleConeLinear R (center (n+1) v) (n+1) := by
  exact ((vertexTuples E).isColimitChainComplexXCofan (ModuleCat.of R R) (n+1)).fac
    (Cofan.mk _ (fun w =>
      ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) w -
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) w ≫
          recursiveTupleSubdivisionComponent R center (n+1) -
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) w ≫
          (tupleChain R (E := E)).d (n+1) n ≫
            recursiveTupleSubdivisionHomotopyComponent R center n) ≫
          tupleConeLinear R (center (n+1) w) (n+1))) ⟨v⟩

end CodexAIGC.MixedHodge.RingAffineVertexChains

