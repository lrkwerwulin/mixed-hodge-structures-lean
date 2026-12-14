import CodexAIGCRecursiveTupleSubdivisionNaturality
import CodexAIGCSimplexVertexRealizationRestriction
import CodexAIGCSmoothSingularSubdivisionComponents

/-! Boundary compatibility for actual smooth singular subdivision, derived
from native universal subdivision naturality and genuine face realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

lemma smoothSingularSubdivisionGenerator_restrict {m n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    smoothSingularSubdivisionGenerator I ((smoothSingularSet (M := M) I).map f.op σ) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex (f i)) ≫
        (simplexVertexSubdivision n).f m ≫
          (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f m := by
  have hr : SSet.chainComplexMap
      (smoothSimplexVertexRealization ((smoothSingularSet (M := M) I).map f.op σ))
        (ModuleCat.of ℝ ℝ) =
      tupleChainMap ℝ (stdSimplex.map f) ≫
        SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    rw [smoothSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := congrArg (fun a => a.f m)
    (simplexVertexSubdivision_barycentric_naturality
      (fun i => stdSimplex.vertex (f i)))
  simp only [HomologicalComplex.comp_f,barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [smoothSingularSubdivisionGenerator]
  rw [hr,HomologicalComplex.comp_f]
  rw [← Category.assoc ((simplexVertexSubdivision m).f m)
    ((tupleChainMap ℝ (stdSimplex.map f)).f m) _]
  rw [hn]
  simp only [Category.assoc]
  rw [← Category.assoc ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
    (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i))
    ((tupleChainMap ℝ (stdSimplex.map f)).f m) _,tupleChainMap_generator]
  congr 2
  funext i
  exact stdSimplex.map_vertex f i

lemma smoothSingularSubdivisionComponent_boundary (I : ModelWithCorners ℝ E H) (n : ℕ) :
    smoothSingularSubdivisionComponent (M := M) I (n+1) ≫
        (smoothSingularChainComplex (M := M) I).d (n+1) n =
      (smoothSingularChainComplex (M := M) I).d (n+1) n ≫
        smoothSingularSubdivisionComponent (M := M) I n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,smoothSingularSubdivisionComponent_generator]
  dsimp only [smoothSingularSubdivisionGenerator]
  simp only [Category.assoc]
  have hc : (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f (n+1) ≫
        (smoothSingularChainComplex (M := M) I).d (n+1) n =
      (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
        (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f n :=
    (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).comm (n+1) n
  rw [hc]
  rw [← Category.assoc ((simplexVertexSubdivision (n+1)).f (n+1))
    ((tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n) _,
    (simplexVertexSubdivision (n+1)).comm (n+1) n]
  simp only [← Category.assoc,SSet.ιChainComplex_d,smoothSingularChainComplex_boundary,
    Preadditive.sum_comp,Preadditive.zsmul_comp,smoothSingularSubdivisionComponent_generator]
  simp only [Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
    (smoothSingularSubdivisionGenerator_restrict σ (SimplexCategory.δ i)).symm

def smoothSingularSubdivision (I : ModelWithCorners ℝ E H) :
    smoothSingularChainComplex (M := M) I ⟶ smoothSingularChainComplex (M := M) I :=
  ChainComplex.ofHom (smoothSingularSubdivisionComponent I)
    (smoothSingularSubdivisionComponent_boundary I)

end CodexAIGC.MixedHodge.SmoothSingular
