import CodexAIGCContinuousSimplexVertexNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-! The actual standard vertex tuple realizes as the original continuous
singular simplex, including the canonical free-chain generator formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma continuousSimplexVertexRealization_vertices {n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk n))
      (fun i => stdSimplex.vertex i) = σ := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n))).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap (fun i => stdSimplex.vertex i) x) =
    TopCat.toSSetObjEquiv (TopCat.of M) _ σ x
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap (fun i => stdSimplex.vertex i) x = (x : Fin (n+1) → ℝ)
  rw [barycentricAmbientMap_vertices]
  rfl

lemma continuousSimplexVertexRealization_generator {n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
      (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n =
        (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ := by
  rw [SSet.ι_chainComplexMap_f,continuousSimplexVertexRealization_vertices]
end CodexAIGC.MixedHodge.ContinuousSingular

