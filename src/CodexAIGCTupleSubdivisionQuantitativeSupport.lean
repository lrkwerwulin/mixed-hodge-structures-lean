import CodexAIGCRecursiveTupleSupport

/-! Quantitative support of genuine recursive centroid subdivision. The
induction uses face diameter monotonicity and the proved centroid-cone
bound, with no assumed subdivision support or quasi-isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Simplicial BigOperators
open CategoryTheory Set Metric
namespace CodexAIGC.MixedHodge.AffineVertexChains
open NativeSimplicialChainSupport SmoothSingular
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def meshRatio (n : ℕ) : ℝ := (n : ℝ)/(n+1)

def meshPredicate {d : ℕ} (v : Fin (d+1) → E) (k : ℕ) (b : ℝ) :
    Set (Fin (k+1) → E) :=
  {w | (∀ i, w i ∈ convexHull ℝ (range v)) ∧ diam (range w) ≤ b}

def meshSupport {d : ℕ} (v : Fin (d+1) → E) (k : ℕ) (b : ℝ) :=
  chainSupport ℝ (vertexTuples E) k (meshPredicate v k b)

lemma face_meshPredicate_le (n : ℕ) (v : Fin (n+2) → E) (i : Fin (n+2)) :
    meshPredicate (v ∘ i.succAbove) n
      (meshRatio n * diam (range (v ∘ i.succAbove))) ⊆
    meshPredicate v n (meshRatio (n+1) * diam (range v)) := by
  intro w hw
  refine ⟨fun j => (convexHull_mono (range_comp_subset_range i.succAbove v)) (hw.1 j), ?_⟩
  have hd := diam_mono (range_comp_subset_range i.succAbove v)
    (finite_range v).isBounded
  have hq : 0 ≤ meshRatio n := by unfold meshRatio; positivity
  have hD : 0 ≤ diam (range v) := diam_nonneg
  exact hw.2.trans ((mul_le_mul_of_nonneg_left hd hq).trans
    (mul_le_mul_of_nonneg_right (subdivisionMeshRatio_mono (Nat.le_succ n)) hD))

lemma cone_meshSupport {n k : ℕ} (v : Fin (n+1) → E) :
    ∀ x ∈ meshSupport v k (meshRatio n * diam (range v)),
    (tupleConeLinear ℝ (finiteVertexCentroid v) k) x ∈
      meshSupport v (k+1) (meshRatio n * diam (range v)) := by
  apply linearMap_preserves_support ℝ (vertexTuples E) k
    (tupleConeLinear ℝ (finiteVertexCentroid v) k).hom _ _
  intro w hw
  have he := congrArg (fun f => f.hom 1)
    (tupleConeLinear_generator ℝ (finiteVertexCentroid v) k w)
  change (tupleConeLinear ℝ (finiteVertexCentroid v) k)
      (generator ℝ (vertexTuples E) k w) =
    generator ℝ (vertexTuples E) (k+1) (tupleCone (finiteVertexCentroid v) k w) at he
  rw [he]
  apply generator_mem
  exact ⟨tupleCentroidCone_vertices_mem_convexHull v w hw.1,
    tupleCentroidCone_diameter v w hw.1 hw.2⟩

lemma tupleSubdivision_generator_mesh : ∀ (n : ℕ) (v : Fin (n+1) → E),
    (tupleSubdivisionComponent n) (generator ℝ (vertexTuples E) n v) ∈
      meshSupport v n (meshRatio n * diam (range v)) := by
  intro n
  induction n with
  | zero =>
    intro v
    apply generator_mem
    refine ⟨fun i => subset_convexHull ℝ _ (mem_range_self i), ?_⟩
    have hr : range v = {v 0} := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        have hi : i = 0 := by apply Fin.ext; omega
        simp only [hi, mem_singleton_iff]
      · intro hx
        exact ⟨0,hx.symm⟩
    simp only [hr, diam_singleton, meshRatio, Nat.cast_zero, zero_div, zero_mul, le_refl]
  | succ n ih =>
    intro v
    let c : TupleCenter E := fun _ w => finiteVertexCentroid w
    have hs := congrArg (fun f => f.hom 1)
      (recursiveTupleSubdivisionComponent_generator_succ c n v)
    change (tupleSubdivisionComponent (n+1)) (generator ℝ (vertexTuples E) (n+1) v) =
      (tupleConeLinear ℝ (finiteVertexCentroid v) n)
        ((tupleSubdivisionComponent n)
          (((tupleChain ℝ).d (n+1) n) (generator ℝ (vertexTuples E) (n+1) v))) at hs
    rw [hs]
    apply cone_meshSupport
    have hb := congrArg (fun f => f.hom 1)
      (SSet.ιChainComplex_d (vertexTuples E) (ModuleCat.of ℝ ℝ) v)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply] at hb
    have hsum : (tupleSubdivisionComponent n)
        (∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) •
          generator ℝ (vertexTuples E) n ((vertexTuples E).δ i v)) ∈
        meshSupport v n (meshRatio (n+1) * diam (range v)) := by
      rw [map_sum]
      apply (meshSupport v n (meshRatio (n+1) * diam (range v))).sum_mem
      intro i hi
      rw [map_zsmul]
      apply (meshSupport v n (meshRatio (n+1) * diam (range v))).toAddSubgroup.zsmul_mem
      exact chainSupport_mono ℝ (vertexTuples E) n (face_meshPredicate_le n v i)
        (ih (v ∘ i.succAbove))
    exact (congrArg (fun x => (tupleSubdivisionComponent n) x) hb).symm ▸ hsum

end CodexAIGC.MixedHodge.AffineVertexChains
