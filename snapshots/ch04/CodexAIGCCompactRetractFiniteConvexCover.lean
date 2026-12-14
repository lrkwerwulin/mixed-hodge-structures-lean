import CodexAIGCCompactAnalyticNeighborhoodRetract
import Mathlib.Analysis.Convex.Contractible

/-! Actual finite convex open neighbourhoods of compact retracts.
The restricted retraction is the original map composed with an inclusion.
No cohomological finite-generation or finite-CW premise is used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Set Topology Metric

namespace CodexAIGC.CompactRetractFiniteConvexCover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_ball_cover_retract {K T : Set E} (hK : IsCompact K)
    (hT : IsOpen T) (hKT : K ⊆ T) (r : C(T, K))
    (hr : ∀ x : K, r (Set.inclusion hKT x) = x) :
    ∃ (t : Finset E) (ε : E → ℝ)
      (hKW : K ⊆ ⋃ i : t, Metric.ball (i : E) (ε i)),
      (∀ i : t, 0 < ε i) ∧
      (⋃ i : t, Metric.ball (i : E) (ε i)) ⊆ T ∧
      ∃ ρ : C((⋃ i : t, Metric.ball (i : E) (ε i)), K),
        ∀ x : K, ρ (Set.inclusion hKW x) = x := by
  classical
  have hball : ∀ x ∈ T, ∃ ε > 0, Metric.ball x ε ⊆ T := Metric.isOpen_iff.1 hT
  choose! ε hε hεT using hball
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ε x))
    (fun x hx => ball_mem_nhds x (hε x (hKT hx)))
  have hWT : (⋃ i : t, Metric.ball (i : E) (ε i)) ⊆ T :=
    Set.iUnion_subset fun i => hεT i (hKT (htK i i.2))
  have hKW : K ⊆ ⋃ i : t, Metric.ball (i : E) (ε i) := by
    intro x hx
    obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.1 (hcov hx)
    exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hx'⟩
  refine ⟨t, ε, hKW, fun i => hε i (hKT (htK i i.2)), hWT,
    r.comp ⟨Set.inclusion hWT, continuous_inclusion hWT⟩, ?_⟩
  intro x
  exact hr x

open MixedHodge.PetersSteenbrink.Ch04

theorem analytic_finite_convex_cover_retract (X : AnalyticManifold)
    [CompactSpace X.space] :
    ∃ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n)))
      (_ : Nonempty (X.space ≃ₜ K)) (t : Finset (EuclideanSpace ℝ (Fin n)))
      (V : t → Set (EuclideanSpace ℝ (Fin n))) (hKW : K ⊆ ⋃ i, V i),
      (∀ i, IsOpen (V i)) ∧ (∀ i, Convex ℝ (V i)) ∧
      ∃ ρ : C((⋃ i, V i), K), ∀ x : K, ρ (Set.inclusion hKW x) = x := by
  obtain ⟨n, K, hK, he, T, hT, hKT, r, hr⟩ :=
    CompactAnalyticNeighborhoodRetract.analytic_compact_neighborhoodRetraction X
  obtain ⟨t, ε, hKW, hε, hWT, ρ, hρ⟩ :=
    finite_ball_cover_retract hK hT hKT r hr
  exact ⟨n, K, he, t, (fun i => Metric.ball (i : EuclideanSpace ℝ (Fin n)) (ε i)),
    hKW, (fun _ => isOpen_ball), (fun i => convex_ball _ _), ρ, hρ⟩

end CodexAIGC.CompactRetractFiniteConvexCover

#print axioms CodexAIGC.CompactRetractFiniteConvexCover.finite_ball_cover_retract
#print axioms CodexAIGC.CompactRetractFiniteConvexCover.analytic_finite_convex_cover_retract
