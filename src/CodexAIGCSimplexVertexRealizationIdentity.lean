import CodexAIGCSimplexVertexRealizationRestriction

/-! The standard vertex generator realizes as the original genuine smooth
singular simplex, independently of its chosen neighborhood extension. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

lemma extendedSimplexVertexRealization_vertices {n : ℕ}
    (s : ExtendedSimplex (M := M) I n) :
    (extendedSimplexVertexRealization s).app (op (SimplexCategory.mk n))
      (fun i => stdSimplex.vertex i) = s.smoothSimplex := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n))).injective
  change (s.barycentricPrecompose (fun i => stdSimplex.vertex i)).continuousSimplex I =
    s.continuousSimplex I
  ext x
  change s.extension ⟨barycentricAmbientMap (fun i => stdSimplex.vertex i) x,_⟩ =
    s.extension ⟨x,_⟩
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap (fun i => stdSimplex.vertex i) x = (x : Fin (n+1) → ℝ)
  rw [barycentricAmbientMap_vertices]
  rfl

lemma smoothSimplexVertexRealization_vertices {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk n))
      (fun i => stdSimplex.vertex i) = σ := by
  rw [smoothSimplexVertexRealization]
  rw [extendedSimplexVertexRealization_vertices]
  apply Subtype.ext
  exact σ.2.choose_spec

lemma smoothSimplexVertexRealization_generator {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of ℝ ℝ) (fun i => stdSimplex.vertex i) ≫
      (SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n =
        (smoothSingularSet (M := M) I).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ := by
  rw [SSet.ι_chainComplexMap_f, smoothSimplexVertexRealization_vertices]

end CodexAIGC.MixedHodge.SmoothSingular
