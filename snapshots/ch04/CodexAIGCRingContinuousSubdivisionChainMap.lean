import CodexAIGCRingTupleSubdivisionNaturality
import CodexAIGCContinuousSimplexVertexNaturality
import CodexAIGCRingContinuousSubdivisionComponents

/-! Boundary compatibility for actual continuous singular subdivision, derived
from native universal subdivision naturality and genuine face realization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial BigOperators
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular ContinuousSingular RingAffineVertexChains
variable (R : Type) [Ring R] {M : Type} [TopologicalSpace M]

lemma continuousSingularSubdivisionGenerator_restrict {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    continuousSingularSubdivisionGenerator R ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of R R) (fun i => stdSimplex.vertex (f i)) ≫
        (simplexVertexSubdivision R n).f m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of R R)).f m := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ))
        (ModuleCat.of R R) =
      tupleChainMap R (stdSimplex.map f) ≫
        SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R) := by
    rw [continuousSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map_comp _ _
  have hn := congrArg (fun a => a.f m)
    (simplexVertexSubdivision_barycentric_naturality R
      (fun i => stdSimplex.vertex (f i)))
  simp only [HomologicalComplex.comp_f,barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [continuousSingularSubdivisionGenerator]
  rw [hr,HomologicalComplex.comp_f]
  rw [← Category.assoc ((simplexVertexSubdivision R m).f m)
    ((tupleChainMap R (stdSimplex.map f)).f m) _]
  rw [hn]
  simp only [Category.assoc]
  rw [← Category.assoc ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
    (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i))
    ((tupleChainMap R (stdSimplex.map f)).f m) _,tupleChainMap_generator]
  congr 2
  funext i
  exact stdSimplex.map_vertex f i

lemma continuousSingularSubdivisionComponent_boundary (n : ℕ) :
    continuousSingularSubdivisionComponent R (M := M) (n+1) ≫
        (continuousSingularChainComplex R (M := M)).d (n+1) n =
      (continuousSingularChainComplex R (M := M)).d (n+1) n ≫
        continuousSingularSubdivisionComponent R (M := M) n := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc,continuousSingularSubdivisionComponent_generator R]
  dsimp only [continuousSingularSubdivisionGenerator]
  simp only [Category.assoc]
  have hc : (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of R R)).f (n+1) ≫
        (continuousSingularChainComplex R (M := M)).d (n+1) n =
      (tupleChain R (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
          (ModuleCat.of R R)).f n :=
    (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of R R)).comm (n+1) n
  rw [hc]
  rw [← Category.assoc ((simplexVertexSubdivision R (n+1)).f (n+1))
    ((tupleChain R (E := stdSimplex ℝ (Fin (n+2)))).d (n+1) n) _,
    (simplexVertexSubdivision R (n+1)).comm (n+1) n]
  simp only [← Category.assoc,SSet.ιChainComplex_d,
    Preadditive.sum_comp,Preadditive.zsmul_comp,continuousSingularSubdivisionComponent_generator R]
  simp only [Category.assoc]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun f => ((-1 : ℤ)^i.val) • f)
    (continuousSingularSubdivisionGenerator_restrict R σ (SimplexCategory.δ i)).symm

def continuousSingularSubdivision :
    continuousSingularChainComplex R (M := M) ⟶ continuousSingularChainComplex R (M := M) :=
  ChainComplex.ofHom (continuousSingularSubdivisionComponent R)
    (continuousSingularSubdivisionComponent_boundary R)

end CodexAIGC.MixedHodge.RingContinuousSingular
