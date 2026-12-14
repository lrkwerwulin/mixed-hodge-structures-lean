import CodexAIGCFiniteFaceCentroidDiameter
import CodexAIGCAffineVertexNativeChainDictionary

/-! Geometric cone bounds for the actual vertex-tuple cone. Lower-dimensional
subdivision bounds remain premises of this geometric helper and must be
proved by the native subdivision induction before its terminal application. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
open AffineVertexChains
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma finiteVertexCentroid_mem_convexHull {n : ℕ} (v : Fin (n+1) → E) :
    finiteVertexCentroid v ∈ convexHull ℝ (range v) := by
  have h := finiteFaceCentroid_mem_convexHull v Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n+1))).Nonempty)
  simpa only [finiteFaceCentroid_eq,Finset.card_univ,Fintype.card_fin,
    Finset.coe_univ,Set.image_univ,finiteVertexCentroid] using h

lemma subdivisionMeshRatio_mono {m n : ℕ} (h : m ≤ n) :
    (m : ℝ) / (m+1) ≤ (n : ℝ) / (n+1) := by
  have hm : (0 : ℝ) < (m : ℝ)+1 := by positivity
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  rw [div_le_div_iff₀ hm hn]
  nlinarith [(Nat.cast_le.mpr h : (m : ℝ) ≤ n)]

lemma tupleCentroidCone_vertices_mem_convexHull {n k : ℕ}
    (v : Fin (n+1) → E) (w : Fin (k+1) → E)
    (hw : ∀ i, w i ∈ convexHull ℝ (range v)) :
    ∀ i, tupleCone (finiteVertexCentroid v) k w i ∈ convexHull ℝ (range v) :=
  tupleCone_vertices_mem (finiteVertexCentroid_mem_convexHull v) k w hw

lemma tupleCentroidCone_diameter {n k : ℕ}
    (v : Fin (n+1) → E) (w : Fin (k+1) → E)
    (hw : ∀ i, w i ∈ convexHull ℝ (range v))
    (hd : diam (range w) ≤ (n : ℝ)/(n+1) * diam (range v)) :
    diam (range (tupleCone (finiteVertexCentroid v) k w)) ≤
      (n : ℝ)/(n+1) * diam (range v) := by
  have hb : (0 : ℝ) ≤ (n : ℝ)/(n+1) * diam (range v) := by positivity
  apply diam_le_of_forall_dist_le hb
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simpa only [tupleCone_zero,dist_self] using hb
    | succ j =>
      simpa only [tupleCone_zero,tupleCone_succ,dist_comm] using
        finiteVertexCentroid_convexHull_distance v (hw j)
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      simpa only [tupleCone_zero,tupleCone_succ] using
        finiteVertexCentroid_convexHull_distance v (hw i)
    | succ j =>
      simp only [tupleCone_succ]
      exact (dist_le_diam_of_mem (finite_range w).isBounded
        (mem_range_self i) (mem_range_self j)).trans hd

end CodexAIGC.MixedHodge.SmoothSingular
