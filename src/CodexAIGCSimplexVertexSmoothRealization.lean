import CodexAIGCAffineVertexSmoothRealization
import CodexAIGCExtendedSimplexBarycentricPrecomposition

/-! Vertex tuples inside an actual source standard simplex realize as
smooth singular simplices in the target manifold. Naturality follows from
the genuine ambient linear composition identity and restriction dictionary.
The resulting map depends only on the actual singular simplex. -/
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

lemma barycentricAmbientMap_reindex {k m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (f : Fin (k+1) → Fin (m+1)) :
    barycentricAmbientMap (v ∘ f) =
      (barycentricAmbientMap v).comp (simplexAmbientMap f) :=
  tupleAmbientMap_reindex (fun j => (v j : Fin (n+1) → ℝ)) f

lemma ExtendedSimplex.barycentricPrecompose_smoothSimplex_reindex {k m n : ℕ}
    (s : ExtendedSimplex (M := M) I n)
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (f : SimplexCategory.mk k ⟶ SimplexCategory.mk m) :
    (s.barycentricPrecompose (v ∘ f)).smoothSimplex =
      (smoothSingularSet (M := M) I).map f.op
        (s.barycentricPrecompose v).smoothSimplex := by
  rw [←ExtendedSimplex.smoothSimplex_restrict]
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op (SimplexCategory.mk k))).injective
  change (s.barycentricPrecompose (v ∘ f)).continuousSimplex I =
    ((s.barycentricPrecompose v).restrict f).continuousSimplex I
  ext x
  change s.extension ⟨barycentricAmbientMap (v ∘ f) x,_⟩ =
    s.extension ⟨barycentricAmbientMap v (simplexAmbientMap f x),_⟩
  congr 1
  apply Subtype.ext
  change barycentricAmbientMap (v ∘ f) x =
    barycentricAmbientMap v (simplexAmbientMap f x)
  rw [barycentricAmbientMap_reindex]
  rfl

def extendedSimplexVertexRealization {n : ℕ} (s : ExtendedSimplex (M := M) I n) :
    vertexTuples (stdSimplex ℝ (Fin (n+1))) ⟶ smoothSingularSet (M := M) I where
  app a := ↾fun v => (s.barycentricPrecompose v).smoothSimplex
  naturality a b f := by
    ext v
    exact s.barycentricPrecompose_smoothSimplex_reindex v f.unop

lemma extendedSimplexVertexRealization_eq {n : ℕ}
    (s t : ExtendedSimplex (M := M) I n)
    (hst : s.singularSimplex I = t.singularSimplex I) :
    extendedSimplexVertexRealization s = extendedSimplexVertexRealization t := by
  apply NatTrans.ext
  funext a
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of M) a).injective
  change (s.barycentricPrecompose v).continuousSimplex I =
    (t.barycentricPrecompose v).continuousSimplex I
  rw [ExtendedSimplex.barycentricPrecompose_continuousSimplex,
    ExtendedSimplex.barycentricPrecompose_continuousSimplex]
  have hc : s.continuousSimplex I = t.continuousSimplex I :=
    ((s.singularSimplex_continuous I).symm.trans
      (congrArg (TopCat.toSSetObjEquiv (TopCat.of M)
        (op (SimplexCategory.mk n))) hst)).trans (t.singularSimplex_continuous I)
  rw [hc]

def smoothSimplexVertexRealization {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n))) :
    vertexTuples (stdSimplex ℝ (Fin (n+1))) ⟶ smoothSingularSet (M := M) I :=
  extendedSimplexVertexRealization σ.2.choose

lemma smoothSimplexVertexRealization_extension {n : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk n)))
    (s : ExtendedSimplex (M := M) I n) (hs : s.singularSimplex I = σ.1) :
    smoothSimplexVertexRealization σ = extendedSimplexVertexRealization s :=
  extendedSimplexVertexRealization_eq _ _ (σ.2.choose_spec.trans hs.symm)

end CodexAIGC.MixedHodge.SmoothSingular
