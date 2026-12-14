import CodexAIGCSimplexVertexRealizationRestriction

/-! Genuine smooth simplex vertex realization commutes with arbitrary affine
barycentric precomposition, proved through actual ambient composition. -/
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

lemma ExtendedSimplex.barycentricPrecompose_comp {k m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (w : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    ((s.barycentricPrecompose v).barycentricPrecompose w).smoothSimplex =
      (s.barycentricPrecompose (fun i => barycentricSimplexMap v (w i))).smoothSimplex := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k))).injective
  change ((s.barycentricPrecompose v).barycentricPrecompose w).continuousSimplex I =
    (s.barycentricPrecompose (fun i => barycentricSimplexMap v (w i))).continuousSimplex I
  ext x
  change s.extension ⟨barycentricAmbientMap v (barycentricAmbientMap w x),_⟩ =
    s.extension ⟨barycentricAmbientMap (fun i => barycentricSimplexMap v (w i)) x,_⟩
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap v (barycentricAmbientMap w x) =
    barycentricAmbientMap (fun i => barycentricSimplexMap v (w i)) x
  rw [barycentricAmbientMap_comp]
  rfl

lemma extendedSimplexVertexRealization_affine {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    extendedSimplexVertexRealization (s.barycentricPrecompose v) =
      tupleSimplicialMap (barycentricSimplexMap v) ≫ extendedSimplexVertexRealization s := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro w
  exact s.barycentricPrecompose_comp v w

lemma smoothSimplexVertexRealization_affine {m n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    smoothSimplexVertexRealization
        ((smoothSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) =
      tupleSimplicialMap (barycentricSimplexMap v) ≫ smoothSimplexVertexRealization σ := by
  rw [smoothSimplexVertexRealization_extension _ (σ.2.choose.barycentricPrecompose v) rfl]
  exact extendedSimplexVertexRealization_affine σ.2.choose v

end CodexAIGC.MixedHodge.SmoothSingular
