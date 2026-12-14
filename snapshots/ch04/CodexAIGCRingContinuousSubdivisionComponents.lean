import CodexAIGCRingSimplexTupleSubdivision
import CodexAIGCContinuousSimplexVertexIdentity

/-! Degreewise genuine subdivision of continuous singular generators through
standard-simplex native vertex chains. Boundary compatibility and support
preservation are separate conclusions, not defining inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Limits Opposite
namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular ContinuousSingular RingAffineVertexChains
variable (R : Type) [Ring R] {M : Type} [TopologicalSpace M]

abbrev continuousSingularChainComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  (TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of R R)

def continuousSingularSubdivisionGenerator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    ModuleCat.of R R ⟶ (continuousSingularChainComplex R (M := M)).X n :=
  (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i) ≫
    (simplexVertexSubdivision R n).f n ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f n

def continuousSingularSubdivisionComponent (n : ℕ) :
    (continuousSingularChainComplex R (M := M)).X n ⟶
      (continuousSingularChainComplex R (M := M)).X n :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of R R) n).desc
    (Cofan.mk _ (continuousSingularSubdivisionGenerator R))

lemma continuousSingularSubdivisionComponent_generator {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex σ ≫
      continuousSingularSubdivisionComponent R n = continuousSingularSubdivisionGenerator R σ :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan (ModuleCat.of R R) n).fac
    (Cofan.mk _ (continuousSingularSubdivisionGenerator R)) ⟨σ⟩

end CodexAIGC.MixedHodge.RingContinuousSingular

