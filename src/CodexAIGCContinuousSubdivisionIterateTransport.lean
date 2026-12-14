import CodexAIGCSubdivisionIterateTransport
import CodexAIGCContinuousSimplexVertexNaturality
import CodexAIGCContinuousSingularSubdivisionChainMap
import CodexAIGCContinuousSimplexVertexIdentity

/-! Actual smooth subdivision intertwines with native standard-simplex
vertex realization on every chain term, proved from affine naturality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma continuousSingularSubdivisionGenerator_affine {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    continuousSingularSubdivisionGenerator
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of ℝ ℝ) v ≫
        (simplexVertexSubdivision n).f m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f m := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v))
        (ModuleCat.of ℝ ℝ) =
      tupleChainMap ℝ (barycentricSimplexMap v) ≫
        SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    change SSet.chainComplexMap (continuousSimplexVertexRealization (continuousSimplexPrecompose σ v))
      (ModuleCat.of ℝ ℝ) = _
    rw [continuousSimplexVertexRealization_affine]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := congrArg (fun a => a.f m) (simplexVertexSubdivision_barycentric_naturality v)
  simp only [HomologicalComplex.comp_f] at hn
  dsimp only [continuousSingularSubdivisionGenerator]
  rw [hr,HomologicalComplex.comp_f]
  rw [←Category.assoc ((simplexVertexSubdivision m).f m)
    ((tupleChainMap ℝ (barycentricSimplexMap v)).f m) _,hn]
  simp only [Category.assoc]
  rw [←Category.assoc ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
    (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i))
    ((tupleChainMap ℝ (barycentricSimplexMap v)).f m) _,tupleChainMap_generator]
  have hv : barycentricSimplexMap v ∘ (fun i => stdSimplex.vertex i) = v := by
    funext i
    exact barycentricSimplexMap_vertex v i
  rw [hv]

lemma continuousSingularSubdivision_realization {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) (m : ℕ) :
    (simplexVertexSubdivision n).f m ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m =
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m ≫
        continuousSingularSubdivisionComponent m := by
  apply SSet.chainComplex_hom_ext
  intro v
  calc
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) v ≫
      ((simplexVertexSubdivision n).f m ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m) =
      continuousSingularSubdivisionGenerator
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) :=
          (continuousSingularSubdivisionGenerator_affine σ v).symm
    _ = (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) ≫
        continuousSingularSubdivisionComponent m :=
          (continuousSingularSubdivisionComponent_generator _).symm
    _ = (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) v ≫
      ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f m ≫
        continuousSingularSubdivisionComponent m) := by
          rw [←Category.assoc,SSet.ι_chainComplexMap_f]

end CodexAIGC.MixedHodge.ContinuousSingular

namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

def iteratedContinuousSingularSubdivision (n k : ℕ) :
    (continuousSingularChainComplex (M := M)).X n →ₗ[ℝ]
      (continuousSingularChainComplex (M := M)).X n :=
  GeneratorEventualSubspace.iterate (continuousSingularSubdivisionComponent n).hom k

lemma continuousSubdivisionIterate_realization {d : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk d)))
    (n k : ℕ) (x : (tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X n) :
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n)
        (iteratedSimplexVertexSubdivision d n k x) =
      iteratedContinuousSingularSubdivision n k
        (((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n) x) := by
  apply GeneratorEventualSubspace.iterate_intertwining
  intro y
  exact ConcreteCategory.congr_hom (continuousSingularSubdivision_realization σ n) y
end CodexAIGC.MixedHodge.ContinuousSingular




