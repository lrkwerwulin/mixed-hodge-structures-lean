import CodexAIGCRingTupleSubdivisionChainMap
import CodexAIGCTupleSubdivisionQuantitativeSupport
import CodexAIGCGeneratorEventualSubspace

/-! Actual centroid-subdivision mesh estimates with arbitrary commutative
coefficient ring. Euclidean geometry remains over the real numbers; all
chain coefficients and support spans retain the original ring R.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial BigOperators
open CategoryTheory Set Metric

namespace CodexAIGC.MixedHodge.RingAffineVertexChains
open AffineVertexChains NativeSimplicialChainSupport SmoothSingular
variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def meshSupport {d : ℕ} (v : Fin (d+1) → E) (n : ℕ) (b : ℝ) :=
  chainSupport R (vertexTuples E) n (meshPredicate v n b)

theorem cone_meshSupport {n k : ℕ} (v : Fin (n+1) → E) :
    ∀ x ∈ meshSupport R v k (meshRatio n * diam (range v)),
      (tupleConeLinear R (finiteVertexCentroid v) k) x ∈
        meshSupport R v (k+1) (meshRatio n * diam (range v)) := by
  apply linearMap_preserves_support R (vertexTuples E) k
    (tupleConeLinear R (finiteVertexCentroid v) k).hom _ _
  intro w hw
  have he := congrArg (fun f => f.hom (1 : R))
    (tupleConeLinear_generator R (finiteVertexCentroid v) k w)
  change (tupleConeLinear R (finiteVertexCentroid v) k)
      (generator R (vertexTuples E) k w) =
    generator R (vertexTuples E) (k+1) (tupleCone (finiteVertexCentroid v) k w) at he
  rw [he]
  apply generator_mem
  exact ⟨tupleCentroidCone_vertices_mem_convexHull v w hw.1,
    tupleCentroidCone_diameter v w hw.1 hw.2⟩

theorem tupleSubdivision_generator_mesh : ∀ (n : ℕ) (v : Fin (n+1) → E),
    (tupleSubdivisionComponent R n) (generator R (vertexTuples E) n v) ∈
      meshSupport R v n (meshRatio n * diam (range v)) := by
  intro n
  induction n with
  | zero =>
    intro v
    apply generator_mem
    refine ⟨fun i => subset_convexHull ℝ _ (mem_range_self i), ?_⟩
    have hr : range v = {v 0} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i = 0 := by apply Fin.ext; omega
        simp only [hi, mem_singleton_iff]
      · intro hx
        exact ⟨0, hx.symm⟩
    simp only [hr, diam_singleton, meshRatio, Nat.cast_zero, zero_div, zero_mul, le_refl]
  | succ n ih =>
    intro v
    let c : TupleCenter E := fun _ w => finiteVertexCentroid w
    have hs := congrArg (fun f => f.hom (1 : R))
      (recursiveTupleSubdivisionComponent_generator_succ R c n v)
    change (tupleSubdivisionComponent R (n+1))
        (generator R (vertexTuples E) (n+1) v) =
      (tupleConeLinear R (finiteVertexCentroid v) n)
        ((tupleSubdivisionComponent R n)
          (((tupleChain R).d (n+1) n) (generator R (vertexTuples E) (n+1) v))) at hs
    rw [hs]
    apply cone_meshSupport R
    have hb := congrArg (fun f => f.hom (1 : R))
      (SSet.ιChainComplex_d (vertexTuples E) (ModuleCat.of R R) v)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at hb
    have hsum : (tupleSubdivisionComponent R n)
        (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
          generator R (vertexTuples E) n ((vertexTuples E).δ i v)) ∈
        meshSupport R v n (meshRatio (n+1) * diam (range v)) := by
      rw [map_sum]
      apply (meshSupport R v n (meshRatio (n+1) * diam (range v))).sum_mem
      intro i hi
      rw [map_zsmul]
      apply (meshSupport R v n (meshRatio (n+1) * diam (range v))).toAddSubgroup.zsmul_mem
      exact chainSupport_mono R (vertexTuples E) n (face_meshPredicate_le n v i)
        (ih (v ∘ i.succAbove))
    exact (congrArg (fun x => (tupleSubdivisionComponent R n) x) hb).symm ▸ hsum

theorem subdivision_meshSupport_step {d : ℕ} (v : Fin (d+1) → E)
    (n : ℕ) (b : ℝ) :
    ∀ x ∈ meshSupport R v n b,
      (tupleSubdivisionComponent R n) x ∈ meshSupport R v n (meshRatio n * b) := by
  apply linearMap_preserves_support R (vertexTuples E) n
    (tupleSubdivisionComponent R n).hom _ _
  intro w hw
  apply chainSupport_mono R (vertexTuples E) n _
    (tupleSubdivision_generator_mesh R n w)
  intro z hz
  refine ⟨fun i => ?_, ?_⟩
  · apply convexHull_min (s := range w) (t := convexHull ℝ (range v))
      (by rintro _ ⟨j, rfl⟩; exact hw.1 j) (convex_convexHull ℝ _) (hz.1 i)
  · have hq : 0 ≤ meshRatio n := by unfold meshRatio; positivity
    exact hz.2.trans (mul_le_mul_of_nonneg_left hw.2 hq)

def iteratedTupleSubdivision (n k : ℕ) :
    (tupleChain R (E := E)).X n →ₗ[R] (tupleChain R (E := E)).X n :=
  GeneratorEventualSubspace.iterate (tupleSubdivisionComponent R n).hom k

theorem iteratedTupleSubdivision_generator_mesh (n k : ℕ) (v : Fin (n+1) → E) :
    iteratedTupleSubdivision R n k (generator R (vertexTuples E) n v) ∈
      meshSupport R v n ((meshRatio n)^k * diam (range v)) := by
  induction k with
  | zero =>
    apply generator_mem
    refine ⟨fun i => subset_convexHull ℝ _ (mem_range_self i), ?_⟩
    simp only [pow_zero, one_mul, le_refl]
  | succ k ih =>
    change (tupleSubdivisionComponent R n)
      (iteratedTupleSubdivision R n k (generator R (vertexTuples E) n v)) ∈ _
    have hs := subdivision_meshSupport_step R v n
      ((meshRatio n)^k * diam (range v)) _ ih
    simpa only [pow_succ', mul_assoc] using hs

end CodexAIGC.MixedHodge.RingAffineVertexChains

#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.cone_meshSupport
#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.tupleSubdivision_generator_mesh
#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.subdivision_meshSupport_step
#print axioms CodexAIGC.MixedHodge.RingAffineVertexChains.iteratedTupleSubdivision_generator_mesh
