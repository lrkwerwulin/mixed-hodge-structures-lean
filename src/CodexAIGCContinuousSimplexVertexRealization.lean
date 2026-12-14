import CodexAIGCSimplexVertexRealizationRestriction

/-! Continuous vertex realization uses only a topological target. All affine
maps are the actual barycentric maps of the standard simplex. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

 def continuousSimplexPrecompose {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk m)) :=
  (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk m))).symm
    ((TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk n)) σ).comp
      ⟨barycentricSimplexMap v,barycentricSimplexMap_continuous v⟩)

lemma continuousSimplexPrecompose_apply {m n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (x : stdSimplex ℝ (Fin (m+1))) :
    TopCat.toSSetObjEquiv (TopCat.of M) _ (continuousSimplexPrecompose σ v) x =
      TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap v x) := by
  simp [continuousSimplexPrecompose]

lemma continuousSimplexPrecompose_reindex {k m n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (f : SimplexCategory.mk k ⟶ SimplexCategory.mk m) :
    continuousSimplexPrecompose σ (v ∘ f) =
      (TopCat.toSSet.obj (TopCat.of M)).map f.op (continuousSimplexPrecompose σ v) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k))).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap (v ∘ f) x) =
    TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap v (stdSimplex.map f x))
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap (v ∘ f) x = barycentricAmbientMap v (simplexAmbientMap f x)
  rw [barycentricAmbientMap_reindex]
  rfl

 def continuousSimplexVertexRealization {n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) :
    vertexTuples (stdSimplex ℝ (Fin (n+1))) ⟶ TopCat.toSSet.obj (TopCat.of M) where
  app a := ↾fun v => continuousSimplexPrecompose σ v
  naturality a b f := by
    ext v
    exact continuousSimplexPrecompose_reindex σ v f.unop
end CodexAIGC.MixedHodge.ContinuousSingular
