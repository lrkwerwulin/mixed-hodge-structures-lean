import CodexAIGCAffineVertexTupleNaturality
import CodexAIGCRingSimplexTupleSubdivision

/-! Actual center-compatible vertex maps commute with recursive native
subdivision, proved by the generator recursion and the true cone square.
Barycentric maps satisfy the center condition by the proved centroid law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains
variable (R : Type) [Ring R] {E F : Type}

lemma recursiveTupleSubdivisionComponent_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) (n : ℕ) :
    recursiveTupleSubdivisionComponent R centerE n ≫ (tupleChainMap R f).f n =
      (tupleChainMap R f).f n ≫ recursiveTupleSubdivisionComponent R centerF n := by
  induction n with
  | zero => simp only [recursiveTupleSubdivisionComponent_zero R,Category.id_comp,Category.comp_id]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    calc
      (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (recursiveTupleSubdivisionComponent R centerE (n+1) ≫ (tupleChainMap R f).f (n+1)) =
        (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (tupleChain R (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent R centerE n ≫
            tupleConeLinear R (centerE (n+1) v) n ≫ (tupleChainMap R f).f (n+1) := by
              rw [← Category.assoc,recursiveTupleSubdivisionComponent_generator_succ R]
              simp only [Category.assoc]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (tupleChain R (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent R centerE n ≫
            (tupleChainMap R f).f n ≫ tupleConeLinear R (centerF (n+1) (f ∘ v)) n := by
              rw [tupleConeLinear_naturality,hcenter]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (tupleChain R (E := E)).d (n+1) n ≫ (tupleChainMap R f).f n ≫
            recursiveTupleSubdivisionComponent R centerF n ≫
              tupleConeLinear R (centerF (n+1) (f ∘ v)) n := by
                rw [← Category.assoc (recursiveTupleSubdivisionComponent R centerE n)
                  ((tupleChainMap R f).f n) _,ih]
                simp only [Category.assoc]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          (tupleChainMap R f).f (n+1) ≫ (tupleChain R (E := F)).d (n+1) n ≫
            recursiveTupleSubdivisionComponent R centerF n ≫
              tupleConeLinear R (centerF (n+1) (f ∘ v)) n := by
                simpa only [Category.assoc] using congrArg (fun a =>
                  (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫ a ≫
                    recursiveTupleSubdivisionComponent R centerF n ≫
                      tupleConeLinear R (centerF (n+1) (f ∘ v)) n)
                  ((tupleChainMap R f).comm (n+1) n).symm
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) ≫
          (tupleChain R (E := F)).d (n+1) n ≫ recursiveTupleSubdivisionComponent R centerF n ≫
            tupleConeLinear R (centerF (n+1) (f ∘ v)) n := by
              rw [← Category.assoc ((vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v)
                ((tupleChainMap R f).f (n+1)) _]
              rw [tupleChainMap_generator]
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of R R) (f ∘ v) ≫
          recursiveTupleSubdivisionComponent R centerF (n+1) :=
        (recursiveTupleSubdivisionComponent_generator_succ R centerF n (f ∘ v)).symm
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of R R) v ≫
          ((tupleChainMap R f).f (n+1) ≫ recursiveTupleSubdivisionComponent R centerF (n+1)) := by
            rw [← Category.assoc,tupleChainMap_generator]

lemma recursiveTupleSubdivision_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) :
    recursiveTupleSubdivision R centerE ≫ tupleChainMap R f =
      tupleChainMap R f ≫ recursiveTupleSubdivision R centerF := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact recursiveTupleSubdivisionComponent_naturality R centerE centerF f hcenter n

lemma simplexVertexSubdivision_barycentric_naturality {m n : ℕ}
    (w : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    simplexVertexSubdivision R m ≫ tupleChainMap R (SmoothSingular.barycentricSimplexMap w) =
      tupleChainMap R (SmoothSingular.barycentricSimplexMap w) ≫ simplexVertexSubdivision R n :=
  recursiveTupleSubdivision_naturality R _ _ _
    (fun _ v => simplexTupleCenter_affine w v)

end CodexAIGC.MixedHodge.RingAffineVertexChains
