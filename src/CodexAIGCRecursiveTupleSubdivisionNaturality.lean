import CodexAIGCAffineVertexTupleNaturality
import CodexAIGCSimplexTupleCentroidSubdivision

/-! Actual center-compatible vertex maps commute with recursive native
subdivision, proved by the generator recursion and the true cone square.
Barycentric maps satisfy the center condition by the proved centroid law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.AffineVertexChains
variable {E F : Type}

lemma recursiveTupleSubdivisionComponent_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) (n : ℕ) :
    recursiveTupleSubdivisionComponent centerE n ≫ (tupleChainMap ℝ f).f n =
      (tupleChainMap ℝ f).f n ≫ recursiveTupleSubdivisionComponent centerF n := by
  induction n with
  | zero => simp only [recursiveTupleSubdivisionComponent_zero,Category.id_comp,Category.comp_id]
  | succ n ih =>
    apply SSet.chainComplex_hom_ext
    intro v
    calc
      (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (recursiveTupleSubdivisionComponent centerE (n+1) ≫ (tupleChainMap ℝ f).f (n+1)) =
        (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent centerE n ≫
            tupleConeLinear ℝ (centerE (n+1) v) n ≫ (tupleChainMap ℝ f).f (n+1) := by
              rw [← Category.assoc,recursiveTupleSubdivisionComponent_generator_succ]
              simp only [Category.assoc]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChain ℝ (E := E)).d (n+1) n ≫ recursiveTupleSubdivisionComponent centerE n ≫
            (tupleChainMap ℝ f).f n ≫ tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) n := by
              rw [tupleConeLinear_naturality,hcenter]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChain ℝ (E := E)).d (n+1) n ≫ (tupleChainMap ℝ f).f n ≫
            recursiveTupleSubdivisionComponent centerF n ≫
              tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) n := by
                rw [← Category.assoc (recursiveTupleSubdivisionComponent centerE n)
                  ((tupleChainMap ℝ f).f n) _,ih]
                simp only [Category.assoc]
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          (tupleChainMap ℝ f).f (n+1) ≫ (tupleChain ℝ (E := F)).d (n+1) n ≫
            recursiveTupleSubdivisionComponent centerF n ≫
              tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) n := by
                simpa only [Category.assoc] using congrArg (fun a =>
                  (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫ a ≫
                    recursiveTupleSubdivisionComponent centerF n ≫
                      tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) n)
                  ((tupleChainMap ℝ f).comm (n+1) n).symm
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) ≫
          (tupleChain ℝ (E := F)).d (n+1) n ≫ recursiveTupleSubdivisionComponent centerF n ≫
            tupleConeLinear ℝ (centerF (n+1) (f ∘ v)) n := by
              rw [← Category.assoc ((vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v)
                ((tupleChainMap ℝ f).f (n+1)) _]
              rw [tupleChainMap_generator]
      _ = (vertexTuples F).ιChainComplex (R := ModuleCat.of ℝ ℝ) (f ∘ v) ≫
          recursiveTupleSubdivisionComponent centerF (n+1) :=
        (recursiveTupleSubdivisionComponent_generator_succ centerF n (f ∘ v)).symm
      _ = (vertexTuples E).ιChainComplex (R := ModuleCat.of ℝ ℝ) v ≫
          ((tupleChainMap ℝ f).f (n+1) ≫ recursiveTupleSubdivisionComponent centerF (n+1)) := by
            rw [← Category.assoc,tupleChainMap_generator]

lemma recursiveTupleSubdivision_naturality
    (centerE : TupleCenter E) (centerF : TupleCenter F) (f : E → F)
    (hcenter : ∀ k v, f (centerE k v) = centerF k (f ∘ v)) :
    recursiveTupleSubdivision centerE ≫ tupleChainMap ℝ f =
      tupleChainMap ℝ f ≫ recursiveTupleSubdivision centerF := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact recursiveTupleSubdivisionComponent_naturality centerE centerF f hcenter n

lemma simplexVertexSubdivision_barycentric_naturality {m n : ℕ}
    (w : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    simplexVertexSubdivision m ≫ tupleChainMap ℝ (SmoothSingular.barycentricSimplexMap w) =
      tupleChainMap ℝ (SmoothSingular.barycentricSimplexMap w) ≫ simplexVertexSubdivision n :=
  recursiveTupleSubdivision_naturality _ _ _
    (fun _ v => simplexTupleCenter_affine w v)

end CodexAIGC.MixedHodge.AffineVertexChains
