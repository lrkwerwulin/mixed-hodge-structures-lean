import CodexAIGCRingSimplexSubdivisionMesh
import CodexAIGCRingContinuousSubdivisionPreservesSmallChains
import CodexAIGCContinuousSubdivisionEventuallySmall

/-! Genuine ring-valued continuous singular chains eventually become
cover-small. Geometry uses the proved Lebesgue scale and mesh estimate;
finite linear combinations use the original R-module generators.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite Set Metric TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open AffineVertexChains SmoothSingular ContinuousSingular RingAffineVertexChains
open NativeSimplicialChainSupport
variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] {J : Type}

theorem continuousSingularSubdivisionGenerator_affine {m n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    continuousSingularSubdivisionGenerator R
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) =
      (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
          (R := ModuleCat.of R R) v ≫
        (simplexVertexSubdivision R n).f m ≫
          (SSet.chainComplexMap (continuousSimplexVertexRealization σ)
            (ModuleCat.of R R)).f m := by
  have hr : SSet.chainComplexMap
      (continuousSimplexVertexRealization
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v))
        (ModuleCat.of R R) =
      tupleChainMap R (barycentricSimplexMap v) ≫
        SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R) := by
    change SSet.chainComplexMap (continuousSimplexVertexRealization (continuousSimplexPrecompose σ v))
      (ModuleCat.of R R) = _
    rw [continuousSimplexVertexRealization_affine]
    exact ((SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)).map_comp _ _
  have hn := congrArg (fun a => a.f m)
    (simplexVertexSubdivision_barycentric_naturality R v)
  simp only [HomologicalComplex.comp_f] at hn
  dsimp only [continuousSingularSubdivisionGenerator]
  rw [hr, HomologicalComplex.comp_f]
  rw [← Category.assoc ((simplexVertexSubdivision R m).f m)
    ((tupleChainMap R (barycentricSimplexMap v)).f m) _, hn]
  simp only [Category.assoc]
  rw [← Category.assoc ((vertexTuples (stdSimplex ℝ (Fin (m+1)))).ιChainComplex
    (R := ModuleCat.of R R) (fun i => stdSimplex.vertex i))
    ((tupleChainMap R (barycentricSimplexMap v)).f m) _, tupleChainMap_generator]
  have hv : barycentricSimplexMap v ∘ (fun i => stdSimplex.vertex i) = v := by
    funext i
    exact barycentricSimplexMap_vertex v i
  rw [hv]

theorem continuousSingularSubdivision_realization {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n))) (m : ℕ) :
    (simplexVertexSubdivision R n).f m ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f m =
      (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f m ≫
        continuousSingularSubdivisionComponent R m := by
  apply SSet.chainComplex_hom_ext
  intro v
  calc
    (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of R R) v ≫
      ((simplexVertexSubdivision R n).f m ≫
        (SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f m) =
      continuousSingularSubdivisionGenerator R
        ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) :=
          (continuousSingularSubdivisionGenerator_affine R σ v).symm
    _ = (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      ((continuousSimplexVertexRealization σ).app (op (SimplexCategory.mk m)) v) ≫
        continuousSingularSubdivisionComponent R m :=
          (continuousSingularSubdivisionComponent_generator R _).symm
    _ = (vertexTuples (stdSimplex ℝ (Fin (n+1)))).ιChainComplex
        (R := ModuleCat.of R R) v ≫
      ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f m ≫
        continuousSingularSubdivisionComponent R m) := by
          rw [← Category.assoc, SSet.ι_chainComplexMap_f]

def iteratedContinuousSingularSubdivision (n k : ℕ) :
    (continuousSingularChainComplex R (M := M)).X n →ₗ[R]
      (continuousSingularChainComplex R (M := M)).X n :=
  GeneratorEventualSubspace.iterate (continuousSingularSubdivisionComponent R n).hom k

theorem continuousSubdivisionIterate_realization {d : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk d)))
    (n k : ℕ) (x : (tupleChain R (E := stdSimplex ℝ (Fin (d+1)))).X n) :
    ((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f n)
        (iteratedSimplexVertexSubdivision R d n k x) =
      iteratedContinuousSingularSubdivision R n k
        (((SSet.chainComplexMap (continuousSimplexVertexRealization σ) (ModuleCat.of R R)).f n) x) := by
  apply RingAffineVertexChains.iterate_intertwining R
  intro y
  exact ConcreteCategory.congr_hom (continuousSingularSubdivision_realization R σ n) y

theorem continuousSingularSubdivision_generator_eventually_small {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of M)).obj (op (SimplexCategory.mk n)))
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision R n k
        (generator R (TopCat.toSSet.obj (TopCat.of M)) n σ) ∈ smallChainSupport R U n := by
  obtain ⟨δ, hδ, hδv⟩ :=
    ContinuousSingular.exists_continuousSimplex_barycentric_cover_scale σ U hcover
  let v : Fin (n+1) → stdSimplex ℝ (Fin (n+1)) := fun i => stdSimplex.vertex i
  let D := diam (range (fun i => (v i : Fin (n+1) → ℝ)))
  obtain ⟨k, hk⟩ := SmoothSingular.exists_subdivision_mesh_scale n D diam_nonneg δ hδ
  let x := generator R (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n v
  have hx := iteratedSimplexVertexSubdivision_generator_mesh R k v
  have hm : ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of R R)).f n) (iteratedSimplexVertexSubdivision R n n k x) ∈
        smallChainSupport R U n := by
    apply chainMap_preserves_support R (vertexTuples (stdSimplex ℝ (Fin (n+1)))) n
      (continuousSimplexVertexRealization σ)
      {w | (∀ i, (w i : Fin (n+1) → ℝ) ∈
        convexHull ℝ (range (fun j => (v j : Fin (n+1) → ℝ)))) ∧
        diam (range (fun i => (w i : Fin (n+1) → ℝ))) ≤ (meshRatio n)^k * D}
      {τ | IsCoverSmall U (op (SimplexCategory.mk n)) τ}
    · intro w hw
      exact hδv n w (lt_of_le_of_lt hw.2 hk)
    · exact hx
  have hn := continuousSubdivisionIterate_realization R σ n k x
  have hg := ConcreteCategory.congr_hom
    (ringContinuousSimplexVertexRealization_generator R σ) (1 : R)
  change ((SSet.chainComplexMap (continuousSimplexVertexRealization σ)
      (ModuleCat.of R R)).f n) x =
    generator R (TopCat.toSSet.obj (TopCat.of M)) n σ at hg
  rw [hg] at hn
  exact ⟨k, hn ▸ hm⟩

theorem continuousSingularSubdivision_eventually_small
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (continuousSingularChainComplex R (M := M)).X n) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision R n k x ∈ smallChainSupport R U n := by
  apply GeneratorEventualSubspace.eventual_of_generators
    (continuousSingularSubdivisionComponent R n).hom (smallChainSupport R U n)
    (continuousSingularSubdivision_preserves_smallSupport R (U := U) n)
    (NativeSimplicialChainGenerators.generators (TopCat.toSSet.obj (TopCat.of M)) R n)
    (NativeSimplicialChainGenerators.generators_span_top (TopCat.toSSet.obj (TopCat.of M)) R n)
  rintro _ ⟨σ, rfl⟩
  exact continuousSingularSubdivision_generator_eventually_small R σ U hcover

theorem continuousSingularSubdivision_eventually_smallRange
    (U : J → Opens M) (hcover : ∀ y : M, ∃ j, y ∈ U j) (n : ℕ)
    (x : (continuousSingularChainComplex R (M := M)).X n) :
    ∃ k : ℕ, iteratedContinuousSingularSubdivision R n k x ∈
      LinearMap.range ((coefficientSmallContinuousInclusion R U).f n).hom := by
  simpa only [← smallChainSupport_eq_range R] using
    (continuousSingularSubdivision_eventually_small R U hcover n x)

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSubdivision_realization
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSubdivision_generator_eventually_small
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousSingularSubdivision_eventually_small
