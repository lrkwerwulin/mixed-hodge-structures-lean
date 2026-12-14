import CodexAIGCNestedFaceCentroidMesh
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Actual iterated face-centroid configurations have uniformly shrinking
mesh and remain in the original convex hull. Chain signs and chain
homotopies are separate constructions. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure FiniteFaceFlag (n : ℕ) where
  face : Fin (n+1) → Finset (Fin (n+1))
  nonempty : ∀ i, (face i).Nonempty
  monotone : Monotone face

def faceFlagCentroidVertices {n : ℕ} (v : Fin (n+1) → E)
    (F : FiniteFaceFlag n) : Fin (n+1) → E :=
  fun i => finiteFaceCentroid v (F.face i)

lemma faceFlagCentroidVertices_mem_convexHull {n : ℕ}
    (v : Fin (n+1) → E) (F : FiniteFaceFlag n) (i : Fin (n+1)) :
    faceFlagCentroidVertices v F i ∈ convexHull ℝ (range v) :=
  convexHull_mono (image_subset_range _ _)
    (finiteFaceCentroid_mem_convexHull v (F.face i) (F.nonempty i))

lemma faceFlagCentroidVertices_diameter {n : ℕ}
    (v : Fin (n+1) → E) (F : FiniteFaceFlag n) :
    diam (range (faceFlagCentroidVertices v F)) ≤
      (n : ℝ)/(n+1) * diam (range v) :=
  faceChainCentroids_diameter v F.face F.nonempty F.monotone

def iteratedFaceFlagCentroidVertices {n : ℕ} (v : Fin (n+1) → E)
    (F : ℕ → FiniteFaceFlag n) : ℕ → (Fin (n+1) → E)
  | 0 => v
  | k+1 => faceFlagCentroidVertices (iteratedFaceFlagCentroidVertices v F k) (F k)

theorem iteratedFaceFlagCentroidVertices_diameter {n : ℕ}
    (v : Fin (n+1) → E) (F : ℕ → FiniteFaceFlag n) (k : ℕ) :
    diam (range (iteratedFaceFlagCentroidVertices v F k)) ≤
      ((n : ℝ)/(n+1))^k * diam (range v) := by
  induction k with
  | zero => simp [iteratedFaceFlagCentroidVertices]
  | succ k ih =>
    calc
      diam (range (iteratedFaceFlagCentroidVertices v F (k+1))) ≤
          (n : ℝ)/(n+1) * diam (range (iteratedFaceFlagCentroidVertices v F k)) :=
        faceFlagCentroidVertices_diameter _ _
      _ ≤ (n : ℝ)/(n+1) * (((n : ℝ)/(n+1))^k * diam (range v)) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((n : ℝ)/(n+1))^(k+1) * diam (range v) := by
        rw [pow_succ]
        ring

theorem iteratedFaceFlagCentroidVertices_mem_convexHull {n : ℕ}
    (v : Fin (n+1) → E) (F : ℕ → FiniteFaceFlag n) (k : ℕ) (i : Fin (n+1)) :
    iteratedFaceFlagCentroidVertices v F k i ∈ convexHull ℝ (range v) := by
  induction k generalizing i with
  | zero => exact subset_convexHull ℝ _ (mem_range_self i)
  | succ k ih =>
    have hs : range (iteratedFaceFlagCentroidVertices v F k) ⊆
        convexHull ℝ (range v) := by
      rintro _ ⟨j,rfl⟩
      exact ih j
    exact convexHull_min hs (convex_convexHull ℝ _)
      (faceFlagCentroidVertices_mem_convexHull _ (F k) i)

theorem exists_uniform_faceFlag_mesh_bound {n : ℕ}
    (v : Fin (n+1) → E) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ F : ℕ → FiniteFaceFlag n,
      diam (range (iteratedFaceFlagCentroidVertices v F k)) < ε := by
  let D := diam (range v)
  have hD : 0 ≤ D := diam_nonneg
  have hq : (n : ℝ)/(n+1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : 0 < D+1)) hq
  refine ⟨k,fun F => ?_⟩
  have hp : 0 ≤ ((n : ℝ)/(n+1))^k := by positivity
  calc
    diam (range (iteratedFaceFlagCentroidVertices v F k)) ≤
        ((n : ℝ)/(n+1))^k * D := iteratedFaceFlagCentroidVertices_diameter v F k
    _ ≤ ((n : ℝ)/(n+1))^k * (D+1) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    _ < (ε/(D+1)) * (D+1) := mul_lt_mul_of_pos_right hk (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

end CodexAIGC.MixedHodge.SmoothSingular
