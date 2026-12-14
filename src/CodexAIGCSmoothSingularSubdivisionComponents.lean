import CodexAIGCSimplexTupleCentroidSubdivision
import CodexAIGCSmoothSingularChainComplex

/-! Degreewise genuine subdivision of smooth singular generators through
standard-simplex native vertex chains. Boundary compatibility and support
preservation are separate conclusions, not defining inputs. -/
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

def smoothSingularSubdivisionGenerator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of ℝ ℝ ⟶ (smoothSingularChainComplex (M := M) I).X n :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    (simplexVertexSubdivision n).f n ≫
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n

def smoothSingularSubdivisionComponent (n : ℕ) :
    (smoothSingularChainComplex (M := M) I).X n ⟶
      (smoothSingularChainComplex (M := M) I).X n :=
  ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).desc
    (Cofan.mk _ (smoothSingularSubdivisionGenerator I))

lemma smoothSingularSubdivisionComponent_generator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (smoothSingularSet (M := M) I).ιChainComplex σ ≫
      smoothSingularSubdivisionComponent I n = smoothSingularSubdivisionGenerator I σ :=
  ((smoothSingularSet (M := M) I).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).fac
    (Cofan.mk _ (smoothSingularSubdivisionGenerator I)) ⟨σ⟩

end CodexAIGC.MixedHodge.SmoothSingular
