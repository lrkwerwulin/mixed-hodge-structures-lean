import CodexAIGCRingTupleSubdivisionHomotopy
import CodexAIGCRingTupleSubdivisionNaturality

/-! Center-compatible maps commute with the actual recursively constructed
homotopy. The center law is the only geometric compatibility condition;
the homotopy square is proved from its generator recursion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
variable (R : Type) [Ring R] {E F : Type}

lemma recursiveTupleSubdivisionHomotopyComponent_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) (n : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent R centerE n ≫
      (tupleChainMap R f).f (n+1) =
      (tupleChainMap R f).f n ≫ recursiveTupleSubdivisionHomotopyComponent R centerF n := by
  induction n with
  | zero => simp only [recursiveTupleSubdivisionHomotopyComponent_zero R, zero_comp, comp_zero]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    let zE := (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        recursiveTupleSubdivisionComponent R centerE (n+1) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
        (tupleChain R (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent R centerE n
    let zF := (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) -
      (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) ≫
        recursiveTupleSubdivisionComponent R centerF (n+1) -
      (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) ≫
        (tupleChain R (E := F)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent R centerF n
    have hz : zE ≫ (tupleChainMap R f).f (n+1) = zF := by
      simp only [zE, zF, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_naturality R centerE centerF f hcenter, ih]
      rw [← (tupleChainMap R f).comm_assoc (n+1) n]
      simp only [← Category.assoc, tupleChainMap_generator]
    calc
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (recursiveTupleSubdivisionHomotopyComponent R centerE (n+1) ≫
            (tupleChainMap R f).f (n+2)) =
        zE ≫ tupleConeLinear R (centerE (n+1) v) (n+1) ≫
          (tupleChainMap R f).f (n+2) := by
            rw [← Category.assoc, recursiveTupleSubdivisionHomotopyComponent_generator R]
            rfl
      _ = zE ≫ (tupleChainMap R f).f (n+1) ≫
          tupleConeLinear R (centerF (n+1) (f ∘ v)) (n+1) := by
            rw [tupleConeLinear_naturality, hcenter]
      _ = zF ≫ tupleConeLinear R (centerF (n+1) (f ∘ v)) (n+1) := by
            rw [← Category.assoc, hz]
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) ≫
          recursiveTupleSubdivisionHomotopyComponent R centerF (n+1) :=
        (recursiveTupleSubdivisionHomotopyComponent_generator R centerF n (f ∘ v)).symm
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          ((tupleChainMap R f).f (n+1) ≫
            recursiveTupleSubdivisionHomotopyComponent R centerF (n+1)) := by
              rw [← Category.assoc, tupleChainMap_generator]

lemma simplexVertexSubdivisionHomotopy_barycentric_naturality {m n : ℕ}
    (w : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) (k : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter m) k ≫
      (tupleChainMap R (SmoothSingular.barycentricSimplexMap w)).f (k+1) =
    (tupleChainMap R (SmoothSingular.barycentricSimplexMap w)).f k ≫
      recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter n) k :=
  recursiveTupleSubdivisionHomotopyComponent_naturality R _ _ _
    (fun _ v => simplexTupleCenter_affine w v) k

end CodexAIGC.MixedHodge.RingAffineVertexChains
