import CodexAIGCRecursiveTupleSubdivisionHomotopyNaturality
import CodexAIGCSmoothSingularSubdivisionChainMap
import CodexAIGCSimplexVertexRealizationIdentity

/-! Smooth singular homotopy components obtained from the local-center
homotopy inside each source standard simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothSingularSubdivisionHomotopyGenerator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of ℝ ℝ ⟶ (smoothSingularChainComplex (M := M) I).X (n+1) :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) n ≫
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f (n+1)

def smoothSingularSubdivisionHomotopyComponent (n : ℕ) :
    (smoothSingularChainComplex (M := M) I).X n ⟶
      (smoothSingularChainComplex (M := M) I).X (n+1) :=
  ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).desc
    (Cofan.mk _ (smoothSingularSubdivisionHomotopyGenerator I))

lemma smoothSingularSubdivisionHomotopyComponent_generator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      smoothSingularSubdivisionHomotopyComponent I n =
        smoothSingularSubdivisionHomotopyGenerator I σ :=
  ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).fac
    (Cofan.mk _ (smoothSingularSubdivisionHomotopyGenerator I)) ⟨σ⟩

lemma smoothSingularSubdivisionHomotopyComponent_zero :
    smoothSingularSubdivisionHomotopyComponent (M := M) I 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [smoothSingularSubdivisionHomotopyComponent_generator]
  simp [smoothSingularSubdivisionHomotopyGenerator,
    recursiveTupleSubdivisionHomotopyComponent_zero]

lemma smoothSingularSubdivisionHomotopyGenerator_restrict {m n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    smoothSingularSubdivisionHomotopyGenerator I
      ((smoothSingularSet (M := M) I).map f.op σ) =
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex (f i)) ≫
        recursiveTupleSubdivisionHomotopyComponent (simplexTupleCenter n) m ≫
          (SSet.chainComplexMap (smoothSimplexVertexRealization σ)
            (ModuleCat.of ℝ ℝ)).f (m+1) := by
  have hr : SSet.chainComplexMap
      (smoothSimplexVertexRealization ((smoothSingularSet (M := M) I).map f.op σ))
        (ModuleCat.of ℝ ℝ) = tupleChainMap ℝ (stdSimplex.map f) ≫
          SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ) := by
    rw [smoothSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat ℝ)).obj (ModuleCat.of ℝ ℝ)).map_comp _ _
  have hn := simplexVertexSubdivisionHomotopy_barycentric_naturality
    (fun i => stdSimplex.vertex (f i)) m
  simp only [barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [smoothSingularSubdivisionHomotopyGenerator]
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

end CodexAIGC.MixedHodge.SmoothSingular
