import CodexAIGCContinuousSimplexVertexRealization

/-! Actual affine composition and face restriction squares for continuous
vertex realization. No target manifold or smoothing hypothesis is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.ContinuousSingular
open AffineVertexChains SmoothSingular
variable {M : Type} [TopologicalSpace M]

lemma continuousSimplexPrecompose_comp {k m n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (w : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    continuousSimplexPrecompose (continuousSimplexPrecompose σ v) w =
      continuousSimplexPrecompose σ (fun i => barycentricSimplexMap v (w i)) := by
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k))).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap v (barycentricSimplexMap w x)) =
    TopCat.toSSetObjEquiv (TopCat.of M) _ σ (barycentricSimplexMap (fun i => barycentricSimplexMap v (w i)) x)
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap v (barycentricAmbientMap w x) =
    barycentricAmbientMap (fun i => barycentricSimplexMap v (w i)) x
  rw [barycentricAmbientMap_comp]
  rfl

lemma continuousSimplexVertexRealization_affine {m n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    continuousSimplexVertexRealization (continuousSimplexPrecompose σ v) =
      tupleSimplicialMap (barycentricSimplexMap v) ≫ continuousSimplexVertexRealization σ := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro w
  exact continuousSimplexPrecompose_comp σ v w

lemma continuousSimplexVertexRealization_restrict {m n : ℕ} (σ :
    (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    continuousSimplexVertexRealization ((TopCat.toSSet.obj (TopCat.of M)).map f.op σ) =
      tupleSimplicialMap (stdSimplex.map f) ≫ continuousSimplexVertexRealization σ := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv (TopCat.of M) a).injective
  ext x
  change TopCat.toSSetObjEquiv (TopCat.of M) _ σ
    (stdSimplex.map f (barycentricSimplexMap v x)) =
      TopCat.toSSetObjEquiv (TopCat.of M) _ σ
        (barycentricSimplexMap (fun i => stdSimplex.map f (v i)) x)
  congr 1
  apply Subtype.ext
  change simplexAmbientMap f (barycentricAmbientMap v x) =
    barycentricAmbientMap (fun i => stdSimplex.map f (v i)) x
  rw [barycentricAmbientMap_stdMap]
  rfl
end CodexAIGC.MixedHodge.ContinuousSingular

