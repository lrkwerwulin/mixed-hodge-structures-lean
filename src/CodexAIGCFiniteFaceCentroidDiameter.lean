import CodexAIGCFiniteSimplexCentroidDiameter

/-! Centroids of actual finite faces, with quantitative diameter bounds.
These estimates apply to face chains without choosing an enumeration. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteFaceCentroid (v : ι → E) (A : Finset ι) : E :=
  A.centerMass (fun _ => (1 : ℝ)) v

lemma finiteFaceCentroid_eq (v : ι → E) (A : Finset ι) :
    finiteFaceCentroid v A = (A.card : ℝ)⁻¹ • ∑ i ∈ A, v i := by
  simp [finiteFaceCentroid,Finset.centerMass]

lemma finiteFaceCentroid_mem_convexHull (v : ι → E) (A : Finset ι)
    (hA : A.Nonempty) :
    finiteFaceCentroid v A ∈ convexHull ℝ (v '' (A : Set ι)) := by
  apply A.centerMass_mem_convexHull (fun _ _ => zero_le_one)
  · simpa using (Nat.cast_pos.mpr hA.card_pos : (0 : ℝ) < A.card)
  · intro i hi
    exact ⟨i,hi,rfl⟩

theorem finiteFaceCentroid_vertex_distance (v : ι → E) (A : Finset ι)
    {i : ι} (hi : i ∈ A) :
    dist (v i) (finiteFaceCentroid v A) ≤
      ((A.card-1 : ℕ) : ℝ) / (A.card : ℝ) * diam (v '' (A : Set ι)) := by
  classical
  let D := diam (v '' (A : Set ι))
  have hc : (0 : ℝ) < A.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,hi⟩)
  have hsum : ∑ j ∈ A, (v i-v j) =
      (A.card : ℝ) • (v i-finiteFaceCentroid v A) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ]
    simp only [finiteFaceCentroid_eq,smul_sub,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  have herase : ∑ j ∈ A.erase i, ‖v i-v j‖ = ∑ j ∈ A, ‖v i-v j‖ := by
    have h := Finset.sum_erase_add (s := A) (f := fun j => ‖v i-v j‖) hi
    simp only [sub_self,norm_zero,add_zero] at h
    exact h
  have hnorm : ‖∑ j ∈ A, (v i-v j)‖ ≤ ((A.card-1 : ℕ) : ℝ) * D := by
    calc
      ‖∑ j ∈ A, (v i-v j)‖ ≤ ∑ j ∈ A, ‖v i-v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ A.erase i, ‖v i-v j‖ := herase.symm
      _ ≤ ∑ _j ∈ A.erase i, D := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [dist_eq_norm] using (dist_le_diam_of_mem
          (A.finite_toSet.image v).isBounded ⟨i,hi,rfl⟩
          ⟨j,(Finset.mem_erase.mp hj).2,rfl⟩)
      _ = ((A.card-1 : ℕ) : ℝ) * D := by
        simp [Finset.card_erase_of_mem hi]
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_pos hc,←dist_eq_norm] at hnorm
  have h : dist (v i) (finiteFaceCentroid v A) ≤
      ((A.card-1 : ℕ) : ℝ) * D / (A.card : ℝ) :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hnorm)
  simpa only [div_mul_eq_mul_div] using h

theorem finiteFaceCentroid_convexHull_distance (v : ι → E) (A : Finset ι)
    {x : E} (hx : x ∈ convexHull ℝ (v '' (A : Set ι))) :
    dist x (finiteFaceCentroid v A) ≤
      ((A.card-1 : ℕ) : ℝ) / (A.card : ℝ) * diam (v '' (A : Set ι)) := by
  have hv : v '' (A : Set ι) ⊆ closedBall (finiteFaceCentroid v A)
      (((A.card-1 : ℕ) : ℝ) / (A.card : ℝ) * diam (v '' (A : Set ι))) := by
    rintro _ ⟨i,hi,rfl⟩
    exact finiteFaceCentroid_vertex_distance v A hi
  exact convexHull_min hv (convex_closedBall _ _) hx

end CodexAIGC.MixedHodge.SmoothSingular
