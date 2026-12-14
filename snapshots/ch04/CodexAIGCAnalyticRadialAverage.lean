import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology

namespace CodexAIGC.AnalyticRadialAverage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

def average (k : ℕ) (f : E → F) (y : E) : F :=
  ∫ t : ℝ in (0 : ℝ)..1, t ^ k • f ((t : ℂ) • y)

def coefficients (k : ℕ) (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ E F :=
  fun n => ((k + n + 1 : ℕ) : ℂ)⁻¹ • p n

private theorem time_mem {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
  rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at ht
  exact ⟨le_of_lt ht.1, ht.2⟩

private theorem term_integral (k n : ℕ) (v : F) :
    (∫ t : ℝ in (0 : ℝ)..1, t ^ (k+n) • v) =
      ((k + n + 1 : ℕ) : ℂ)⁻¹ • v := by
  rw [intervalIntegral.integral_smul_const, integral_pow]
  have h : ((1 : ℝ) ^ (k + n + 1) - 0 ^ (k + n + 1)) / (↑(k+n) + 1) =
      ((k + n + 1 : ℕ) : ℝ)⁻¹ := by simp [one_div]
  rw [h, ← algebraMap_smul ℂ]
  congr 1
  change (((((k+n+1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) = ((k+n+1 : ℕ) : ℂ)⁻¹
  simp

omit [CompleteSpace F] in
private theorem term_scaled (p : FormalMultilinearSeries ℂ E F) (k n : ℕ) (t : ℝ)
    (y : E) :
    t ^ k • p n (fun _ => (t : ℂ) • y) = t ^ (k+n) • p n (fun _ => y) := by
  rw [(p n).map_smul_univ (fun _ => (t : ℂ)) (fun _ => y), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Complex.ofReal_pow]
  change t ^ k • ((algebraMap ℝ ℂ (t ^ n)) • p n (fun _ => y)) = _
  rw [algebraMap_smul, smul_smul, ← pow_add]

set_option maxHeartbeats 300000 in
theorem hasFPowerSeriesOnBall {f : E → F} {p : FormalMultilinearSeries ℂ E F} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 r) (k : ℕ) :
    HasFPowerSeriesOnBall (average k f) (coefficients k p) 0 r := by
  refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le ?_), hp.r_pos, ?_⟩
  · intro n
    rw [coefficients, norm_smul, norm_inv, Complex.norm_natCast]
    have hn : (1 : ℝ) ≤ (k + n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (k+n)
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)
  · intro y hy
    rw [zero_add]
    have hy' : ‖y‖ₑ < r := by simpa only [Metric.mem_eball, edist_zero_right] using hy
    let B (n : ℕ) := ‖p n‖ * ‖y‖ ^ n
    have hbRadius : (↑(‖y‖₊ : NNReal) : ℝ≥0∞) < p.radius := hy'.trans_le hp.r_le
    have hB : Summable B := p.summable_norm_mul_pow (r := ‖y‖₊) hbRadius
    let term (n : ℕ) (t : ℝ) := t ^ (k+n) • p n (fun _ => y)
    have hsum : HasSum (fun n => ∫ t : ℝ in (0 : ℝ)..1, term n t)
        (average k f y) := by
      unfold average
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => B n) ?_ ?_ ?_ intervalIntegrable_const ?_
      · intro n
        exact ((continuous_id.pow (k+n)).smul continuous_const).aestronglyMeasurable
      · intro n
        apply Filter.Eventually.of_forall
        intro t ht
        have htn : ‖t ^ (k+n)‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (time_mem ht).1 _)]
          exact pow_le_one₀ (time_mem ht).1 (time_mem ht).2
        change ‖t ^ (k+n) • p n (fun _ => y)‖ ≤ B n
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) htn).trans ?_
        simpa only [B, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (p n).le_opNorm (fun _ => y)
      · exact Filter.Eventually.of_forall fun _ _ => hB
      · apply Filter.Eventually.of_forall
        intro t ht
        have hnorm : ‖(t : ℂ) • y‖ ≤ ‖y‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (time_mem ht).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (time_mem ht).2
        have he : ‖(t : ℂ) • y‖ₑ ≤ ‖y‖ₑ := enorm_le_iff_norm_le.2 hnorm
        have hz : (t : ℂ) • y ∈ eball (0 : E) r := by
          simpa only [Metric.mem_eball, edist_zero_right] using he.trans_lt hy'
        have hs := (hp.hasSum hz).const_smul (t ^ k)
        rw [zero_add] at hs
        have heq : (fun n => t ^ k • p n (fun _ => (t : ℂ) • y)) = (fun n => term n t) :=
          funext fun n => term_scaled p k n t y
        rw [← heq]
        exact hs
    have heq : (fun n => ∫ t : ℝ in (0 : ℝ)..1, term n t) =
        (fun n => coefficients k p n (fun _ => y)) :=
      funext fun n => term_integral k n (p n (fun _ => y))
    rw [← heq]
    exact hsum

end CodexAIGC.AnalyticRadialAverage

#print axioms CodexAIGC.AnalyticRadialAverage.hasFPowerSeriesOnBall
