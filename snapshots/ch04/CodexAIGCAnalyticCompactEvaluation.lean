import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
set_option autoImplicit false

open Metric
open scoped Topology BigOperators ENNReal

namespace CodexAIGC.ComplexAnalysis

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [CompactSpace K] [NormedSpace ℂ E] in
private theorem eval_update {n : ℕ} (u : Fin n → C(K, E)) (i : Fin n)
    (A : C(K, E)) (t : K) [DecidableEq (Fin n)] :
    (fun j => Function.update u i A j t) =
      Function.update (fun j => u j t) i (A t) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp only [Function.update_of_ne h]

private def pointwiseMultilinear {n : ℕ} (a : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) :
    MultilinearMap ℂ (fun _ : Fin n => C(K, E)) C(K, ℂ) where
  toFun u := ⟨fun t => a (fun i => u i t),
    a.cont.comp (continuous_pi fun i => (u i).continuous)⟩
  map_update_add' := by
    intro _ u i A B
    ext t
    change a (fun j => Function.update u i (A + B) j t) =
      a (fun j => Function.update u i A j t) + a (fun j => Function.update u i B j t)
    simpa only [eval_update, ContinuousMap.add_apply] using
      a.map_update_add (fun j => u j t) i (A t) (B t)
  map_update_smul' := by
    intro _ u i c A
    ext t
    change a (fun j => Function.update u i (c • A) j t) =
      c • a (fun j => Function.update u i A j t)
    simpa only [eval_update, ContinuousMap.smul_apply] using
      a.map_update_smul (fun j => u j t) i c (A t)

private theorem pointwiseMultilinear_bound {n : ℕ}
    (a : ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ) (u : Fin n → C(K, E)) :
    ‖pointwiseMultilinear K a u‖ ≤ ‖a‖ * ∏ i, ‖u i‖ := by
  apply (ContinuousMap.norm_le (pointwiseMultilinear K a u) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))).2
  intro t
  exact a.le_opNorm_mul_prod_of_le (m := fun i => u i t) (fun i => (u i).norm_coe_le_norm t)

private def pointwiseSeries (p : FormalMultilinearSeries ℂ E ℂ) :
    FormalMultilinearSeries ℂ C(K, E) C(K, ℂ) :=
  fun n => (pointwiseMultilinear K (p n)).mkContinuous ‖p n‖ (pointwiseMultilinear_bound K (p n))

private theorem pointwiseSeries_radius (p : FormalMultilinearSeries ℂ E ℂ) :
    p.radius ≤ (pointwiseSeries K p).radius :=
  FormalMultilinearSeries.radius_le_of_le fun n =>
    ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (pointwiseMultilinear_bound K (p n))

/-- Evaluation of a holomorphic function on a compact family is itself
holomorphic in the family, in the sup norm near the constant family. -/
theorem exists_analytic_compact_evaluation {f : E → ℂ} {x : E}
    {p : FormalMultilinearSeries ℂ E ℂ} {r : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p x r) :
    ∃ F : C(K, E) → C(K, ℂ),
      AnalyticOnNhd ℂ F (eball (ContinuousMap.const K x) r) ∧
      ∀ u ∈ eball (ContinuousMap.const K x) r, ∀ t : K, F u t = f (u t) := by
  let P := pointwiseSeries K p
  let c := ContinuousMap.const K x
  let F : C(K, E) → C(K, ℂ) := fun u => P.sum (u - c)
  refine ⟨F, ?_, ?_⟩
  · intro u hu
    have hnorm : ‖u - c‖ₑ < r := by simpa only [mem_eball, edist_eq_enorm_sub] using hu
    have hP : u - c ∈ eball 0 P.radius :=
      mem_eball_zero_iff.mpr (hnorm.trans_le (hp.r_le.trans (pointwiseSeries_radius K p)))
    exact (P.analyticOnNhd _ hP).comp (f := fun v : C(K, E) => v - c)
      (analyticAt_id.sub analyticAt_const)
  · intro u hu t
    have hnorm : ‖u - c‖ₑ < r := by simpa only [mem_eball, edist_eq_enorm_sub] using hu
    have hP : u - c ∈ eball 0 P.radius :=
      mem_eball_zero_iff.mpr (hnorm.trans_le (hp.r_le.trans (pointwiseSeries_radius K p)))
    have hte : ‖u t - x‖ₑ ≤ ‖u - c‖ₑ := by
      exact enorm_le_iff_norm_le.mpr ((u - c).norm_coe_le_norm t)
    have hut : u t ∈ eball x r := by
      simpa only [mem_eball, edist_eq_enorm_sub] using hte.trans_lt hnorm
    have hSum := (ContinuousMap.evalCLM ℂ t).hasSum (P.hasSum hP)
    change HasSum (fun n => p n (fun _ => u t - x)) (F u t) at hSum
    exact hSum.unique (hp.hasSum_sub hut)

#print axioms exists_analytic_compact_evaluation

end CodexAIGC.ComplexAnalysis
