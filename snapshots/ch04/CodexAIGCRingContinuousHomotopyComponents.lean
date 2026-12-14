import CodexAIGCRingTupleHomotopyNaturality
import CodexAIGCRingContinuousSubdivisionChainMap
import CodexAIGCContinuousSimplexVertexIdentity

/-! Continuous singular homotopy components obtained from the local-center
homotopy inside each source standard simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular ContinuousSingular RingAffineVertexChains
variable (R : Type) [Ring R] {M : Type} [TopologicalSpace M]

def continuousSingularSubdivisionHomotopyGenerator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of R R ⟶ (continuousSingularChainComplex R (M := M)).X (n+1) :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
    recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter n) n ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f (n+1)

def continuousSingularSubdivisionHomotopyComponent (n : ℕ) :
    (continuousSingularChainComplex R (M := M)).X n ⟶
      (continuousSingularChainComplex R (M := M)).X (n+1) :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of R R) n).desc
    (Cofan.mk _ (continuousSingularSubdivisionHomotopyGenerator R))

lemma continuousSingularSubdivisionHomotopyComponent_generator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionHomotopyComponent R n =
        continuousSingularSubdivisionHomotopyGenerator R σ :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of R R) n).fac
    (Cofan.mk _ (continuousSingularSubdivisionHomotopyGenerator R)) ⟨σ⟩

lemma continuousSingularSubdivisionHomotopyComponent_zero :
    continuousSingularSubdivisionHomotopyComponent R (M := M) 0 = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [continuousSingularSubdivisionHomotopyComponent_generator R]
  simp [continuousSingularSubdivisionHomotopyGenerator,
    recursiveTupleSubdivisionHomotopyComponent_zero R]

lemma continuousSingularSubdivisionHomotopyGenerator_restrict {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    continuousSingularSubdivisionHomotopyGenerator R
      ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) =
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex (f i)) ≫
        recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter n) m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of R R)).f (m+1) := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ))
        (ModuleCat.of R R) = tupleChainMap R (stdSimplex.map f) ≫
          SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R) := by
    rw [continuousSimplexVertexRealization_restrict]
    exact ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map_comp _ _
  have hn := simplexVertexSubdivisionHomotopy_barycentric_naturality R
    (fun i => stdSimplex.vertex (f i)) m
  simp only [barycentricSimplexMap_vertices_reindex] at hn
  dsimp only [continuousSingularSubdivisionHomotopyGenerator]
  rw [hr, HomologicalComplex.comp_f]
  rw [← Category.assoc
    (recursiveTupleSubdivisionHomotopyComponent R (simplexTupleCenter m) m)
    ((tupleChainMap R (stdSimplex.map f)).f (m+1)) _, hn]
  simp only [Category.assoc]
  rw [← Category.assoc
    ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i))
    ((tupleChainMap R (stdSimplex.map f)).f m) _, tupleChainMap_generator]
  congr 2
  funext i
  exact stdSimplex.map_vertex f i

end CodexAIGC.MixedHodge.RingContinuousSingular
