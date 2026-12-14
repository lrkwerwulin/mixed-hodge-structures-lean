import CodexAIGCSimplexTupleCentroidSubdivision
import CodexAIGCContinuousSimplexVertexIdentity

/-! Degreewise genuine subdivision of continuous singular generators through
standard-simplex native vertex chains. Boundary compatibility and support
preservation are separate conclusions, not defining inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

abbrev continuousSingularChainComplex : ChainComplex (ModuleCat.{0} ℝ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℝ ℝ)

def continuousSingularSubdivisionGenerator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of ℝ ℝ ⟶ (continuousSingularChainComplex (M := M)).X n :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
    (simplexVertexSubdivision n).f n ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n

def continuousSingularSubdivisionComponent (n : ℕ) :
    (continuousSingularChainComplex (M := M)).X n ⟶
      (continuousSingularChainComplex (M := M)).X n :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).desc
    (Cofan.mk _ (continuousSingularSubdivisionGenerator))

lemma continuousSingularSubdivisionComponent_generator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionComponent n = continuousSingularSubdivisionGenerator σ :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of ℝ ℝ) n).fac
    (Cofan.mk _ (continuousSingularSubdivisionGenerator)) ⟨σ⟩

end CodexAIGC.MixedHodge.ContinuousSingular
