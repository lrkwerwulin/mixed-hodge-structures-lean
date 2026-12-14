import CodexAIGCRingTupleSubdivisionMesh
import CodexAIGCRingTupleSubdivisionNaturality
import CodexAIGCStandardSimplexVertexRetraction

/-! Ring-valued chains on actual real standard simplices inherit the
ambient geometric mesh bound through an explicit vertex retraction.
No vector-space structure is imposed on the standard-simplex subtype.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial
open CategoryTheory Set Metric

namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains NativeSimplicialChainSupport SmoothSingular
variable (R : Type) [CommRing R]

theorem tupleChainMap_comp {E F G : Type} (f : E → F) (g : F → G) :
    tupleChainMap R (g ∘ f) = tupleChainMap R f ≫ tupleChainMap R g := by
  dsimp only [tupleChainMap]
  rw [tupleSimplicialMap_comp]
  exact ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map_comp _ _

theorem tupleChainMap_id (E : Type) : tupleChainMap R (id : E → E) = 𝟙 _ := by
  dsimp only [tupleChainMap]
  rw [tupleSimplicialMap_id]
  exact ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map_id _

theorem simplexAmbientVertexChain_retraction (n : ℕ) :
    tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) ≫
      tupleChainMap R (simplexAmbientVertexRetraction n) = 𝟙 _ := by
  rw [← tupleChainMap_comp R]
  have h : simplexAmbientVertexRetraction n ∘
      (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) = id := by
    funext x
    exact simplexAmbientVertexRetraction_coe n x
  rw [h, tupleChainMap_id R]

theorem simplexVertexSubdivision_ambient_naturality (n : ℕ) :
    simplexVertexSubdivision R n ≫
        tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) =
      tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (n+1)) → (Fin (n+1) → ℝ)) ≫
        (tupleSubdivision R : tupleChain R (E := Fin (n+1) → ℝ) ⟶ _) :=
  recursiveTupleSubdivision_naturality R (simplexTupleCenter n)
    (fun _ v => finiteVertexCentroid v) Subtype.val (fun _ _ => rfl)

def simplexMeshSupport {d n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1)))
    (k : ℕ) (b : ℝ) :
    Submodule R ((tupleChain R (E := stdSimplex ℝ (Fin (d+1)))).X k) :=
  chainSupport R (vertexTuples (stdSimplex ℝ (Fin (d+1)))) k
    {w | (∀ i, (w i : Fin (d+1) → ℝ) ∈
      convexHull ℝ (range (fun j => (v j : Fin (d+1) → ℝ)))) ∧
      diam (range (fun i => (w i : Fin (d+1) → ℝ))) ≤ b}

theorem simplexAmbientVertexRetraction_mesh {d n : ℕ}
    (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1))) (k : ℕ) (b : ℝ) :
    ∀ x ∈ meshSupport R (fun j => (v j : Fin (d+1) → ℝ)) k b,
      ((tupleChainMap R (simplexAmbientVertexRetraction d)).f k) x ∈
        simplexMeshSupport R v k b := by
  apply chainMap_preserves_support R (vertexTuples (Fin (d+1) → ℝ)) k
    (tupleSimplicialMap (simplexAmbientVertexRetraction d))
    (meshPredicate (fun j => (v j : Fin (d+1) → ℝ)) k b) _
  intro w hw
  have hm : ∀ i, w i ∈ stdSimplex ℝ (Fin (d+1)) := by
    intro i
    exact (convexHull_min (by rintro _ ⟨j, rfl⟩; exact (v j).2)
      (convex_stdSimplex ℝ (Fin (d+1)))) (hw.1 i)
  have he : (fun i => (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ)) = w := by
    funext i
    exact simplexAmbientVertexRetraction_val d (w i) (hm i)
  change (∀ i, (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ) ∈
    convexHull ℝ (range (fun j => (v j : Fin (d+1) → ℝ)))) ∧
      diam (range (fun i => (simplexAmbientVertexRetraction d (w i) : Fin (d+1) → ℝ))) ≤ b
  refine ⟨fun i => ?_, ?_⟩
  · rw [simplexAmbientVertexRetraction_val d (w i) (hm i)]
    exact hw.1 i
  · rw [he]
    exact hw.2

theorem iterate_intertwining {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    [Module R A] [Module R B] (f : A →ₗ[R] A) (g : B →ₗ[R] B) (h : A →ₗ[R] B)
    (hc : ∀ x, h (f x) = g (h x)) (k : ℕ) (x : A) :
    h (GeneratorEventualSubspace.iterate f k x) =
      GeneratorEventualSubspace.iterate g k (h x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change h (f (GeneratorEventualSubspace.iterate f k x)) =
      g (GeneratorEventualSubspace.iterate g k (h x))
    rw [hc, ih]

def iteratedSimplexVertexSubdivision (d n k : ℕ) :
    (tupleChain R (E := stdSimplex ℝ (Fin (d+1)))).X n →ₗ[R]
      (tupleChain R (E := stdSimplex ℝ (Fin (d+1)))).X n :=
  GeneratorEventualSubspace.iterate ((simplexVertexSubdivision R d).f n).hom k

theorem simplexSubdivisionIterate_ambient (d n k : ℕ)
    (x : (tupleChain R (E := stdSimplex ℝ (Fin (d+1)))).X n) :
    ((tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ))).f n)
        (iteratedSimplexVertexSubdivision R d n k x) =
      iteratedTupleSubdivision R n k
        (((tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
          (Fin (d+1) → ℝ))).f n) x) := by
  apply iterate_intertwining R
  intro y
  exact ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (simplexVertexSubdivision_ambient_naturality R d)) y

theorem iteratedSimplexVertexSubdivision_generator_mesh {d n : ℕ}
    (k : ℕ) (v : Fin (n+1) → stdSimplex ℝ (Fin (d+1))) :
    iteratedSimplexVertexSubdivision R d n k
        (generator R (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v) ∈
      simplexMeshSupport R v n
        ((meshRatio n)^k * diam (range (fun i => (v i : Fin (d+1) → ℝ)))) := by
  let x := generator R (vertexTuples (stdSimplex ℝ (Fin (d+1)))) n v
  have hn := simplexSubdivisionIterate_ambient R d n k x
  have hg := ConcreteCategory.congr_hom
    (tupleChainMap_generator R
      (Subtype.val : stdSimplex ℝ (Fin (d+1)) → (Fin (d+1) → ℝ)) n v) (1 : R)
  change ((tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
      (Fin (d+1) → ℝ))).f n) x =
    generator R (vertexTuples (Fin (d+1) → ℝ)) n
      (fun i => (v i : Fin (d+1) → ℝ)) at hg
  rw [hg] at hn
  have hb := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f n) (simplexAmbientVertexChain_retraction R d))
      (iteratedSimplexVertexSubdivision R d n k x)
  change ((tupleChainMap R (simplexAmbientVertexRetraction d)).f n)
    (((tupleChainMap R (Subtype.val : stdSimplex ℝ (Fin (d+1)) →
      (Fin (d+1) → ℝ))).f n) (iteratedSimplexVertexSubdivision R d n k x)) =
        iteratedSimplexVertexSubdivision R d n k x at hb
  have he := hb.symm.trans (congrArg
    (fun y => ((tupleChainMap R (simplexAmbientVertexRetraction d)).f n) y) hn)
  change iteratedSimplexVertexSubdivision R d n k x ∈ _
  rw [he]
  exact simplexAmbientVertexRetraction_mesh R v n _ _
    (iteratedTupleSubdivision_generator_mesh R n k (fun i => (v i : Fin (d+1) → ℝ)))

end CodexAIGC.MixedHodge.RingAffineVertexChains

#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.simplexAmbientVertexChain_retraction
#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.simplexVertexSubdivision_ambient_naturality
#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.iteratedSimplexVertexSubdivision_generator_mesh
