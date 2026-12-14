import CodexAIGCSmoothSingularSimplexRestriction

/-! Actual affine maps specified by vertices in the target standard
simplex. Their global linear extensions support genuine subdivision
precomposition, beyond vertex maps in the simplex category. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.SmoothSingular

def barycentricAmbientMap {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    (Fin (m+1) → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (v i : Fin (n+1) → ℝ)

lemma barycentricAmbientMap_apply {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (x : Fin (m+1) → ℝ) (j : Fin (n+1)) :
    barycentricAmbientMap v x j = ∑ i, x i * v i j := by
  simp [barycentricAmbientMap, Finset.sum_apply]

lemma barycentricAmbientMap_mem {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (x : stdSimplex ℝ (Fin (m+1))) :
    barycentricAmbientMap v x ∈ stdSimplex ℝ (Fin (n+1)) := by
  constructor
  · intro j
    rw [barycentricAmbientMap_apply]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (x.2.1 i) ((v i).2.1 j))
  · simp_rw [barycentricAmbientMap_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,stdSimplex.sum_eq_one,mul_one]
    exact x.2.2

def barycentricSimplexMap {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    stdSimplex ℝ (Fin (m+1)) → stdSimplex ℝ (Fin (n+1)) :=
  fun x => ⟨barycentricAmbientMap v x,barycentricAmbientMap_mem v x⟩

lemma barycentricSimplexMap_continuous {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) :
    Continuous (barycentricSimplexMap v) :=
  ((barycentricAmbientMap v).continuous.comp continuous_subtype_val).subtype_mk _

lemma barycentricAmbientMap_comp {k m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (w : Fin (k+1) → stdSimplex ℝ (Fin (m+1))) :
    barycentricAmbientMap (fun i => barycentricSimplexMap v (w i)) =
      (barycentricAmbientMap v).comp (barycentricAmbientMap w) := by
  apply ContinuousLinearMap.ext
  intro x
  funext j
  simp only [ContinuousLinearMap.comp_apply,barycentricAmbientMap_apply]
  change (∑ i, x i * (barycentricAmbientMap v (w i)) j) =
    ∑ a, (∑ i, x i * w i a) * v a j
  simp only [barycentricAmbientMap_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

lemma barycentricSimplexMap_vertex {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) (i : Fin (m+1)) :
    barycentricSimplexMap v (stdSimplex.vertex i) = v i := by
  apply Subtype.ext
  funext j
  simp [barycentricSimplexMap,barycentricAmbientMap_apply,Pi.single_apply]
  rfl

end CodexAIGC.MixedHodge.SmoothSingular
