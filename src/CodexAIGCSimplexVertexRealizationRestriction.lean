import CodexAIGCSimplexVertexSmoothRealization
import CodexAIGCBarycentricSimplexSupport
import CodexAIGCAffineVertexTupleNaturality

/-! Actual standard-simplex vertex realization commutes with every simplex
restriction. The comparison is proved on genuine smooth simplices through
the ambient linear extension; extension choices do not enter its statement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff BigOperators
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

lemma barycentricAmbientMap_vertices (n : ℕ) :
    barycentricAmbientMap (fun i : Fin (n+1) => stdSimplex.vertex i) =
      ContinuousLinearMap.id ℝ (Fin (n+1) → ℝ) := by
  apply ContinuousLinearMap.ext
  intro x
  funext j
  simp [barycentricAmbientMap_apply,Pi.single_apply]

lemma barycentricAmbientMap_stdMap {k m n : ℕ}
    (f : Fin (m+1) → Fin (n+1))
    (v : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    barycentricAmbientMap (fun i => stdSimplex.map f (v i)) =
      (simplexAmbientMap f).comp (barycentricAmbientMap v) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.comp_apply,barycentricAmbientMap_weighted_sum]
  change (∑ i, x i • (simplexAmbientMap f) (v i)) =
    (simplexAmbientMap f) (∑ i, x i • (v i : Fin (m+1) → ℝ))
  simp only [map_sum,map_smul]

lemma barycentricSimplexMap_vertices_reindex {m n : ℕ}
    (f : Fin (m+1) → Fin (n+1)) :
    barycentricSimplexMap (fun i => stdSimplex.vertex (f i)) = stdSimplex.map f := by
  funext x
  apply Subtype.ext
  change barycentricAmbientMap ((fun j : Fin (n+1) => stdSimplex.vertex j) ∘ f) x =
    (simplexAmbientMap f) x
  rw [barycentricAmbientMap_reindex,barycentricAmbientMap_vertices]
  rfl

lemma ExtendedSimplex.barycentricPrecompose_restrict {k m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (v : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    ((s.restrict f).barycentricPrecompose v).smoothSimplex =
      (s.barycentricPrecompose (fun i => stdSimplex.map f (v i))).smoothSimplex := by
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k))).injective
  change ((s.restrict f).barycentricPrecompose v).continuousSimplex I =
    (s.barycentricPrecompose (fun i => stdSimplex.map f (v i))).continuousSimplex I
  ext x
  change s.extension ⟨simplexAmbientMap f (barycentricAmbientMap v x),_⟩ =
    s.extension ⟨barycentricAmbientMap (fun i => stdSimplex.map f (v i)) x,_⟩
  congr 1
  apply Subtype.ext
  change simplexAmbientMap f (barycentricAmbientMap v x) =
    barycentricAmbientMap (fun i => stdSimplex.map f (v i)) x
  rw [barycentricAmbientMap_stdMap]
  rfl

lemma extendedSimplexVertexRealization_restrict {m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    extendedSimplexVertexRealization (s.restrict f) =
      tupleSimplicialMap (stdSimplex.map f) ≫ extendedSimplexVertexRealization s := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro v
  exact s.barycentricPrecompose_restrict f v

lemma smoothSimplexVertexRealization_restrict {m n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    smoothSimplexVertexRealization ((smoothSingularSet (M := M) I).map f.op σ) =
      tupleSimplicialMap (stdSimplex.map f) ≫ smoothSimplexVertexRealization σ := by
  let s : ExtendedSimplex (M := M) I n := σ.2.choose
  have hs : s.singularSimplex I = σ.1 := σ.2.choose_spec
  rw [smoothSimplexVertexRealization_extension _ (s.restrict f) (by
    exact (s.restrict_singularSimplex f).trans
      (congrArg (fun t => (TopCat.toSSet.obj (TopCat.of M)).map f.op t) hs))]
  rw [smoothSimplexVertexRealization_extension σ s hs]
  exact extendedSimplexVertexRealization_restrict s f

end CodexAIGC.MixedHodge.SmoothSingular
