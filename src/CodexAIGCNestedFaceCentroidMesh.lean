import CodexAIGCFiniteFaceCentroidDiameter

/-! Quantitative mesh decrease for actual chains of nonempty faces.
No chain subdivision or small-chain comparison is an assumption or result. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem nestedFaceCentroid_distance {n : ℕ} (v : Fin (n+1) → E)
    (A B : Finset (Fin (n+1))) (hA : A.Nonempty) (hAB : A ⊆ B) :
    dist (finiteFaceCentroid v A) (finiteFaceCentroid v B) ≤
      (n : ℝ)/(n+1) * diam (range v) := by
  have hB : B.Nonempty := hA.mono hAB
  have hmem : finiteFaceCentroid v A ∈ convexHull ℝ (v '' (B : Set (Fin (n+1)))) :=
    convexHull_mono (image_mono hAB) (finiteFaceCentroid_mem_convexHull v A hA)
  have hface := finiteFaceCentroid_convexHull_distance v B hmem
  have hd : diam (v '' (B : Set (Fin (n+1)))) ≤ diam (range v) :=
    diam_mono (image_subset_range _ _) (finite_range v).isBounded
  have hc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hn : (0 : ℝ) < n+1 := by positivity
  have hcard : B.card ≤ n+1 := by simpa using Finset.card_le_univ B
  have hcardR : (B.card : ℝ) ≤ n+1 := by exact_mod_cast hcard
  have hone : 1 ≤ B.card := hB.card_pos
  have hratio : ((B.card-1 : ℕ) : ℝ)/(B.card : ℝ) ≤ (n : ℝ)/(n+1) := by
    rw [Nat.cast_sub hone,Nat.cast_one]
    apply (div_le_div_iff₀ hc hn).mpr
    nlinarith
  calc
    dist (finiteFaceCentroid v A) (finiteFaceCentroid v B) ≤
        ((B.card-1 : ℕ) : ℝ)/(B.card : ℝ) * diam (v '' (B : Set (Fin (n+1)))) := hface
    _ ≤ ((B.card-1 : ℕ) : ℝ)/(B.card : ℝ) * diam (range v) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (n : ℝ)/(n+1) * diam (range v) :=
      mul_le_mul_of_nonneg_right hratio diam_nonneg

theorem faceChainCentroids_diameter {n m : ℕ} (v : Fin (n+1) → E)
    (F : Fin (m+1) → Finset (Fin (n+1))) (hF : ∀ i, (F i).Nonempty)
    (hchain : Monotone F) :
    diam (range (fun i => finiteFaceCentroid v (F i))) ≤
      (n : ℝ)/(n+1) * diam (range v) := by
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rcases le_total i j with hij | hji
  · exact nestedFaceCentroid_distance v (F i) (F j) (hF i) (hchain hij)
  · rw [dist_comm]
    exact nestedFaceCentroid_distance v (F j) (F i) (hF j) (hchain hji)

end CodexAIGC.MixedHodge.SmoothSingular
