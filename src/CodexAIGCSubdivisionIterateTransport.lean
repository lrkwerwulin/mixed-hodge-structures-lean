import CodexAIGCTupleSubdivisionIteratedMesh
import CodexAIGCSimplexSubdivisionQuantitativeSupport
import CodexAIGCSmoothSubdivisionRealizationNaturality

/-! Genuine iterates inherit proved native subdivision intertwining and
quantitative support. Standard-simplex and smooth chain iterates use the
same actual linear recursion as the finite-generation algebra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite Set Metric
namespace CodexAIGC.MixedHodge

namespace GeneratorEventualSubspace
lemma iterate_intertwining {R A B : Type*} [Semiring R]
    [AddCommMonoid A] [AddCommMonoid B] [Module R A] [Module R B]
    (f : A →ₗ[R] A) (g : B →ₗ[R] B) (h : A →ₗ[R] B)
    (hc : ∀ x, h (f x) = g (h x)) (k : ℕ) (x : A) :
    h (iterate f k x) = iterate g k (h x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change h (f (iterate f k x)) = g (iterate g k (h x))
    rw [hc,ih]
end GeneratorEventualSubspace

namespace AffineVertexChains
open NativeSimplicialChainSupport SmoothSingular

def iteratedSimplexVertexSubdivision (d n k : ℕ) :
    (tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X n →ₗ[ℝ]
      (tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X n :=
  GeneratorEventualSubspace.iterate ((simplexVertexSubdivision d).f n).hom k

lemma simplexSubdivisionIterate_ambient (d n k : ℕ)
    (x : (tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X n) :
    ((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ))).f n)
        (iteratedSimplexVertexSubdivision d n k x) =
      iteratedTupleSubdivision n k
        (((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
          (Fin (d+1) → ℝ))).f n) x) := by
  apply GeneratorEventualSubspace.iterate_intertwining
  intro y
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (simplexVertexSubdivision_ambient_naturality d)) y

lemma iteratedSimplexVertexSubdivision_generator_mesh {d n : ℕ}
    (k : ℕ) (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1))) :
    iteratedSimplexVertexSubdivision d n k
        (generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v) ∈
      simplexMeshSupport v n
        ((meshRatio n)^k * diam (range (fun i => (v i : Fin (d+1) → ℝ)))) := by
  let x := generator ℝ (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v
  have hn := simplexSubdivisionIterate_ambient d n k x
  have hg := ConcreteCategory.congr_hom
    (tupleChainMap_generator ℝ
      (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ)) n v) (1 : ℝ)
  change ((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
      (Fin (d+1) → ℝ))).f n) x =
    generator ℝ (vertexTuples (Fin (d+1) → ℝ)) n
      (fun i => (v i : Fin (d+1) → ℝ)) at hg
  rw [hg] at hn
  have hb := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (simplexAmbientVertexChain_retraction d))
      (iteratedSimplexVertexSubdivision d n k x)
  change ((tupleChainMap ℝ (simplexAmbientVertexRetraction d)).f n)
    (((tupleChainMap ℝ (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
      (Fin (d+1) → ℝ))).f n) (iteratedSimplexVertexSubdivision d n k x)) =
        iteratedSimplexVertexSubdivision d n k x at hb
  have he := hb.symm.trans (congrArg
    (fun y => ((tupleChainMap ℝ (simplexAmbientVertexRetraction d)).f n) y) hn)
  change iteratedSimplexVertexSubdivision d n k x ∈ _
  rw [he]
  exact simplexAmbientVertexRetraction_mesh v n _ _
    (iteratedTupleSubdivision_generator_mesh n k (fun i => (v i : Fin (d+1) → ℝ)))
end AffineVertexChains

namespace SmoothSingular
open AffineVertexChains
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}

def iteratedSmoothSingularSubdivision (I : ModelWithCorners ℝ E H) (n k : ℕ) :
    (smoothSingularChainComplex (M := M) I).X n →ₗ[ℝ]
      (smoothSingularChainComplex (M := M) I).X n :=
  GeneratorEventualSubspace.iterate (smoothSingularSubdivisionComponent I n).hom k

lemma smoothSubdivisionIterate_realization {d : ℕ}
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk d)))
    (n k : ℕ) (x : (tupleChain ℝ (E := stdSimplex ℝ (Fin (d+1)))).X n) :
    ((SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n)
        (iteratedSimplexVertexSubdivision d n k x) =
      iteratedSmoothSingularSubdivision I n k
        (((SSet.chainComplexMap (smoothSimplexVertexRealization σ) (ModuleCat.of ℝ ℝ)).f n) x) := by
  apply GeneratorEventualSubspace.iterate_intertwining
  intro y
  exact ConcreteCategory.congr_hom (smoothSingularSubdivision_realization σ n) y
end SmoothSingular
end CodexAIGC.MixedHodge
