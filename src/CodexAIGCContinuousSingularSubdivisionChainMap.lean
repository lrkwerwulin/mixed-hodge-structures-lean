import CodexAIGCRecursiveTupleSubdivisionNaturality
import CodexAIGCContinuousSimplexVertexNaturality
import CodexAIGCContinuousSingularSubdivisionComponents

/-! Boundary compatibility for actual continuous singular subdivision, derived
from native universal subdivision naturality and genuine face realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma continuousSingularSubdivisionGenerator_restrict {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    continuousSingularSubdivisionGenerator ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex (f i)) ≫
        (simplexVertexSubdivision n).f m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f m := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ))
        (ModuleCat.of ℝ ℝ) =
      tupleChainMap ℝ (stdSimplex.map f) ≫
        SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    rw [continuousSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := congrArg (fun a => a.f m)
    (simplexVertexSubdivision_barycentric_naturality
      (fun i => stdSimplex.vertex (f i)))
  simp only [HomologicalComplex.comp_f,barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [continuousSingularSubdivisionGenerator]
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

lemma continuousSingularSubdivisionComponent_boundary (n : ℕ) :
    continuousSingularSubdivisionComponent (M := M) (n+1) ≫
        (continuousSingularChainComplex (M := M)).d (n+1) n =
      (continuousSingularChainComplex (M := M)).d (n+1) n ≫
        continuousSingularSubdivisionComponent (M := M) n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,continuousSingularSubdivisionComponent_generator]
  dsimp only [continuousSingularSubdivisionGenerator]
  simp only [Category.assoc]
  have hc : (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).f (n+1) ≫
        (continuousSingularChainComplex (M := M)).d (n+1) n =
      (tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of ℝ ℝ)).f n :=
    (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of ℝ ℝ)).comm (n+1) n
  rw [hc]
  rw [← Category.assoc ((simplexVertexSubdivision (n+1)).f (n+1))
    ((tupleChain ℝ (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n) _,
    (simplexVertexSubdivision (n+1)).comm (n+1) n]
  simp only [← Category.assoc,SSet.ιChainComplex_d,
    Preadditive.sum_comp,Preadditive.zsmul_comp,continuousSingularSubdivisionComponent_generator]
  simp only [Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
    (continuousSingularSubdivisionGenerator_restrict σ (SimplexCategory.δ i)).symm

def continuousSingularSubdivision :
    continuousSingularChainComplex (M := M) ⟶ continuousSingularChainComplex (M := M) :=
  ChainComplex.ofHom (continuousSingularSubdivisionComponent)
    (continuousSingularSubdivisionComponent_boundary)

end CodexAIGC.MixedHodge.ContinuousSingular
