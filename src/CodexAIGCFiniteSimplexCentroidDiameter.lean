import Mathlib.Analysis.Normed.Module.Convex

/-! A finite simplex centroid estimate proved directly by summing vertex
differences. This supplies a geometric ingredient for actual barycentric
subdivision; no chain subdivision or quasi-isomorphism is asserted. -/
noncomputable section
open scoped BigOperators
open Metric Set
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def finiteVertexCentroid {n : ℕ} (v : Fin (n+1) → E) : E :=
  ((n+1 : ℕ) : ℝ)⁻¹ • ∑ i, v i

theorem finiteVertexCentroid_vertex_distance {n : ℕ}
    (v : Fin (n+1) → E) (i : Fin (n+1)) :
    dist (v i) (finiteVertexCentroid v) ≤
      (n : ℝ) / (n+1) * Metric.diam (Set.range v) := by
  let D := Metric.diam (Set.range v)
  have hc : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hsum : ∑ j, (v i - v j) =
      ((n+1 : ℕ) : ℝ) • (v i - finiteVertexCentroid v) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
    rw [←Nat.cast_smul_eq_nsmul ℝ]
    simp only [finiteVertexCentroid,smul_sub,smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
  have herase : ∑ j ∈ Finset.univ.erase i, ‖v i - v j‖ = ∑ j, ‖v i - v j‖ := by
    have h := Finset.sum_erase_add (s := Finset.univ) (f := fun j => ‖v i-v j‖)
      (by simp : i ∈ (Finset.univ : Finset (Fin (n+1))))
    simp only [sub_self,norm_zero,add_zero] at h
    exact h
  have hnorm : ‖∑ j, (v i-v j)‖ ≤ (n : ℝ) * D := by
    calc
      ‖∑ j, (v i-v j)‖ ≤ ∑ j, ‖v i-v j‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase i, ‖v i-v j‖ := herase.symm
      _ ≤ ∑ _j ∈ Finset.univ.erase i, D := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem
          (Set.finite_range v).isBounded (Set.mem_range_self i) (Set.mem_range_self j)
      _ = (n : ℝ) * D := by simp
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_pos hc,←dist_eq_norm] at hnorm
  have h : dist (v i) (finiteVertexCentroid v) ≤
      (n : ℝ) * D / ((n+1 : ℕ) : ℝ) :=
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hnorm)
  simpa only [Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div] using h

theorem finiteVertexCentroid_convexHull_distance {n : ℕ}
    (v : Fin (n+1) → E) {x : E} (hx : x ∈ convexHull ℝ (Set.range v)) :
    dist x (finiteVertexCentroid v) ≤
      (n : ℝ) / (n+1) * Metric.diam (Set.range v) := by
  have hv : Set.range v ⊆ closedBall (finiteVertexCentroid v)
      ((n : ℝ) / (n+1) * Metric.diam (Set.range v)) := by
    rintro _ ⟨i,rfl⟩
    exact finiteVertexCentroid_vertex_distance v i
  exact convexHull_min hv (convex_closedBall _ _) hx

end CodexAIGC.MixedHodge.SmoothSingular
