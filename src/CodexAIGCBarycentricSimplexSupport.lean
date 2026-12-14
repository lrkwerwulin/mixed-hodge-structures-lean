import CodexAIGCSimplexBarycentricLinearMaps
import CodexAIGCIteratedFaceFlagMesh

/-! Barycentric realization has actual convex-hull support and diameter
control. Iterated face-centroid configurations remain standard-simplex
vertices by the convexity proof, rather than an assumed membership datum. -/
noncomputable section
open scoped BigOperators
open Set Metric
namespace CodexAIGC.MixedHodge.SmoothSingular

lemma barycentricAmbientMap_weighted_sum {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1))) (x : Fin (m+1) → ℝ) :
    barycentricAmbientMap v x = ∑ i, x i • (v i : Fin (n+1) → ℝ) := by
  funext j
  simp [barycentricAmbientMap_apply,Finset.sum_apply]

lemma barycentricSimplexMap_mem_convexHull {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (x : stdSimplex ℝ (Fin (m+1))) :
    (barycentricSimplexMap v x : Fin (n+1) → ℝ) ∈
      convexHull ℝ (range (fun i => (v i : Fin (n+1) → ℝ))) := by
  change barycentricAmbientMap v x ∈ _
  rw [barycentricAmbientMap_weighted_sum]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => x.2.1 i) x.2.2
    (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

lemma barycentricSimplexMap_distance {m n : ℕ}
    (v : Fin (m+1) → stdSimplex ℝ (Fin (n+1)))
    (x y : stdSimplex ℝ (Fin (m+1))) :
    dist (barycentricSimplexMap v x) (barycentricSimplexMap v y) ≤
      diam (range (fun i => (v i : Fin (n+1) → ℝ))) := by
  change dist (barycentricAmbientMap v x) (barycentricAmbientMap v y) ≤ _
  calc
    _ ≤ diam (convexHull ℝ (range (fun i => (v i : Fin (n+1) → ℝ)))) :=
      dist_le_diam_of_mem
        (isBounded_convexHull.mpr (finite_range _).isBounded)
        (barycentricSimplexMap_mem_convexHull v x)
        (barycentricSimplexMap_mem_convexHull v y)
    _ = _ := convexHull_diam _

def iteratedSimplexFaceFlagVertices {n : ℕ}
    (v : Fin (n+1) → stdSimplex ℝ (Fin (n+1)))
    (F : ℕ → FiniteFaceFlag n) (k : ℕ) (i : Fin (n+1)) :
    stdSimplex ℝ (Fin (n+1)) :=
  ⟨iteratedFaceFlagCentroidVertices (fun j => (v j : Fin (n+1) → ℝ)) F k i,
    convexHull_min (by rintro _ ⟨j,rfl⟩; exact (v j).2)
      (convex_stdSimplex ℝ (Fin (n+1)))
      (iteratedFaceFlagCentroidVertices_mem_convexHull _ F k i)⟩

lemma exists_uniform_simplexFaceFlag_mesh_bound {n : ℕ}
    (v : Fin (n+1) → stdSimplex ℝ (Fin (n+1))) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ F : ℕ → FiniteFaceFlag n,
      diam (range (fun i =>
        (iteratedSimplexFaceFlagVertices v F k i : Fin (n+1) → ℝ))) < ε :=
  exists_uniform_faceFlag_mesh_bound (fun j => (v j : Fin (n+1) → ℝ)) ε hε

end CodexAIGC.MixedHodge.SmoothSingular
