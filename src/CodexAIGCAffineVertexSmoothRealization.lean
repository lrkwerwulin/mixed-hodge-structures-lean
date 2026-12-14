import CodexAIGCAffineVertexTupleDictionary
import CodexAIGCSmoothSingularSimplicialSet
import Mathlib.Analysis.Convex.Combination

/-!  Affine vertex tuples define genuine smooth singular
simplices in a real normed space. This only constructs their realization and
convex support; no small-chain equivalence is asserted. -/
noncomputable section
open scoped BigOperators Manifold ContDiff
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.AffineVertexChains
open SmoothSingular
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual affine realization on the ambient barycentric coordinates. -/
def tupleAmbientMap {n : ℕ} (v : Fin (n+1) → E) :
    (Fin (n+1) → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i)

theorem tupleAmbientMap_apply {n : ℕ} (v : Fin (n+1) → E)
    (x : Fin (n+1) → ℝ) : tupleAmbientMap v x = ∑ i, x i • v i := by
  simp [tupleAmbientMap]

theorem tupleAmbientMap_single {n : ℕ} (v : Fin (n+1) → E)
    (i : Fin (n+1)) (c : ℝ) : tupleAmbientMap v (Pi.single i c) = c • v i := by
  classical
  simp [tupleAmbientMap_apply, Pi.single_apply]

theorem tupleAmbientMap_reindex {m n : ℕ} (v : Fin (n+1) → E)
    (f : Fin (m+1) → Fin (n+1)) :
    tupleAmbientMap (v ∘ f) = (tupleAmbientMap v).comp (simplexAmbientMap f) := by
  classical
  ext x
  rw [← Finset.univ_sum_single x]
  simp only [map_sum, ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [simplexAmbientMap, LinearMap.coe_toContinuousLinearMap',
    FunOnFinite.linearMap_piSingle, tupleAmbientMap_single, Function.comp_apply]

/-- A full-space smooth extension, rather than a smoothness predicate assumed
for the continuous simplex. -/
def tupleExtendedSimplex {n : ℕ} (v : Fin (n+1) → E) :
    ExtendedSimplex (M := E) 𝓘(ℝ,E) n where
  neighborhood := ⊤
  contains _ := by trivial
  extension x := tupleAmbientMap v x.1
  smooth := (tupleAmbientMap v).contDiff.contMDiff.comp contMDiff_subtype_val

theorem tupleExtendedSimplex_apply {n : ℕ} (v : Fin (n+1) → E)
    (x : stdSimplex ℝ (Fin (n+1))) :
    (tupleExtendedSimplex v).continuousSimplex 𝓘(ℝ,E) x = ∑ i, x i • v i :=
  tupleAmbientMap_apply v x

theorem tupleExtendedSimplex_reindex {m n : ℕ} (v : Fin (n+1) → E)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (tupleExtendedSimplex (v ∘ f)).smoothSimplex =
      (smoothSingularSet (M := E) 𝓘(ℝ,E)).map f.op
        (tupleExtendedSimplex v).smoothSimplex := by
  rw [← ExtendedSimplex.smoothSimplex_restrict]
  apply Subtype.ext
  apply (TopCat.toSSetObjEquiv (TopCat.of E) (op (SimplexCategory.mk m))).injective
  ext x
  change tupleAmbientMap (v ∘ f) x = tupleAmbientMap v (simplexAmbientMap f x)
  rw [tupleAmbientMap_reindex]
  rfl

/-- The actual simplicial natural transformation, covering faces and
 degeneracies through the same arbitrary simplex-map identity. -/
def tupleSmoothRealization : vertexTuples E ⟶ smoothSingularSet (M := E) 𝓘(ℝ,E) where
  app a := ↾fun v => (tupleExtendedSimplex v).smoothSimplex
  naturality a b f := by
    ext v
    exact tupleExtendedSimplex_reindex v f.unop

theorem tupleRealization_mem_convex {n : ℕ} (v : Fin (n+1) → E)
    {A : Set E} (hA : Convex ℝ A) (hv : ∀ i, v i ∈ A)
    (x : stdSimplex ℝ (Fin (n+1))) :
    (tupleExtendedSimplex v).continuousSimplex 𝓘(ℝ,E) x ∈ A := by
  rw [tupleExtendedSimplex_apply]
  exact hA.sum_mem (fun i _ => stdSimplex.zero_le x i) (stdSimplex.sum_eq_one x) (fun i _ => hv i)

theorem tupleRealization_mem_convexHull {n : ℕ} (v : Fin (n+1) → E)
    (x : stdSimplex ℝ (Fin (n+1))) :
    (tupleExtendedSimplex v).continuousSimplex 𝓘(ℝ,E) x ∈ convexHull ℝ (Set.range v) := by
  apply tupleRealization_mem_convex v (convex_convexHull ℝ _) _ x
  intro i
  exact subset_convexHull ℝ _ ⟨i,rfl⟩

end CodexAIGC.MixedHodge.AffineVertexChains

