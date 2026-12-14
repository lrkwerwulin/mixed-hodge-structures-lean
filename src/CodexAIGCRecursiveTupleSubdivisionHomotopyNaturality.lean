import CodexAIGCRecursiveTupleSubdivisionHomotopy
import CodexAIGCRecursiveTupleSubdivisionNaturality

/-! Center-compatible maps commute with the actual recursively constructed
homotopy. The center law is the only geometric compatibility condition;
the homotopy square is proved from its generator recursion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E F : Type}

lemma recursiveTupleSubdivisionHomotopyComponent_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) (n : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent centerE n ≫
      (tupleChainMap ℝ f).f (n+1) =
      (tupleChainMap ℝ f).f n ≫ recursiveTupleSubdivisionHomotopyComponent centerF n := by
  induction n with
  | zero => simp only [recursiveTupleSubdivisionHomotopyComponent_zero, zero_comp, comp_zero]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    let zE := (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        recursiveTupleSubdivisionComponent centerE (n+1) -
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
        (tupleChain ℝ (E := E)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent centerE n
    let zF := (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) -
      (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) ≫
        recursiveTupleSubdivisionComponent centerF (n+1) -
      (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) ≫
        (tupleChain ℝ (E := F)).d (n+1) n ≫
          recursiveTupleSubdivisionHomotopyComponent centerF n
    have hz : zE ≫ (tupleChainMap ℝ f).f (n+1) = zF := by
      simp only [zE, zF, Preadditive.sub_comp, Category.assoc]
      rw [recursiveTupleSubdivisionComponent_naturality centerE centerF f hcenter, ih]
      rw [← (tupleChainMap ℝ f).comm_assoc (n+1) n]
      simp only [← Category.assoc, tupleChainMap_generator]
    calc
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (recursiveTupleSubdivisionHomotopyComponent centerE (n+1) ≫
            (tupleChainMap ℝ f).f (n+2)) =
        zE ≫ tupleConeLinear ℝ (centerE (n+1) v) (n+1) ≫
          (tupleChainMap ℝ f).f (n+2) := by
            rw [← Category.assoc, recursiveTupleSubdivisionHomotopyComponent_generator]
            rfl
      _ = zE ≫ (tupleChainMap ℝ f).f (n+1) ≫
          tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) (n+1) := by
            rw [tupleConeLinear_naturality, hcenter]
      _ = zF ≫ tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) (n+1) := by
            rw [← Category.assoc, hz]
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) ≫
          recursiveTupleSubdivisionHomotopyComponent centerF (n+1) :=
        (recursiveTupleSubdivisionHomotopyComponent_generator centerF n (f ∘ v)).symm
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          ((tupleChainMap ℝ f).f (n+1) ≫
            recursiveTupleSubdivisionHomotopyComponent centerF (n+1)) := by
              rw [← Category.assoc, tupleChainMap_generator]

lemma simplexVertexSubdivisionHomotopy_barycentric_naturality {m n : ℕ}
    (w : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) (k : ℕ) :
    recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter m) k ≫
      (tupleChainMap ℝ (SmoothSingular.barycentricSimplexMap w)).f (k+1) =
    (tupleChainMap ℝ (SmoothSingular.barycentricSimplexMap w)).f k ≫
      recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) k :=
  recursiveTupleSubdivisionHomotopyComponent_naturality _ _ _
    (fun _ v => simplexTupleCenter_affine w v) k

end CodexAIGC.MixedHodge.AffineVertexChains
