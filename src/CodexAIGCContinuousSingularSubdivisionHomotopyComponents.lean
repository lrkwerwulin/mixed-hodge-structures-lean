import CodexAIGCRecursiveTupleSubdivisionHomotopyNaturality
import CodexAIGCContinuousSingularSubdivisionChainMap
import CodexAIGCContinuousSimplexVertexIdentity

/-! Continuous singular homotopy components obtained from the local-center
homotopy inside each source standard simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

def continuousSingularSubdivisionHomotopyGenerator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of ℝ ℝ ⟶ (continuousSingularChainComplex (M := M)).X (n+1) :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) n ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f (n+1)

def continuousSingularSubdivisionHomotopyComponent (n : ℕ) :
    (continuousSingularChainComplex (M := M)).X n ⟶
      (continuousSingularChainComplex (M := M)).X (n+1) :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).desc
    (Cofan.mk _ (continuousSingularSubdivisionHomotopyGenerator))

lemma continuousSingularSubdivisionHomotopyComponent_generator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionHomotopyComponent n =
        continuousSingularSubdivisionHomotopyGenerator σ :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).fac
    (Cofan.mk _ (continuousSingularSubdivisionHomotopyGenerator)) ⟨σ⟩

lemma continuousSingularSubdivisionHomotopyComponent_zero :
    continuousSingularSubdivisionHomotopyComponent (M := M) 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [continuousSingularSubdivisionHomotopyComponent_generator]
  simp [continuousSingularSubdivisionHomotopyGenerator,
    recursiveTupleSubdivisionHomotopyComponent_zero]

lemma continuousSingularSubdivisionHomotopyGenerator_restrict {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    continuousSingularSubdivisionHomotopyGenerator
      ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) =
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex (f i)) ≫
        recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f (m+1) := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ))
        (ModuleCat.of ℝ ℝ) = tupleChainMap ℝ (stdSimplex.map f) ≫
          SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    rw [continuousSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := simplexVertexSubdivisionHomotopy_barycentric_naturality
    (fun i => stdSimplex.vertex (f i)) m
  simp only [barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [continuousSingularSubdivisionHomotopyGenerator]
  rw [hr, HomologicalComplex.comp_f]
  rw [← Category.assoc
    (recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter m) m)
    ((tupleChainMap ℝ (stdSimplex.map f)).f (m+1)) _, hn]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i))
    ((tupleChainMap ℝ (stdSimplex.map f)).f m) _, tupleChainMap_generator]
  congr 2
  funext i
  exact stdSimplex.map_vertex f i

end CodexAIGC.MixedHodge.ContinuousSingular
