import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology

namespace CodexAIGC.AnalyticContractionAverage

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

def average (L : ℝ → E →L[ℂ] E) (f : E → F) (x : E) (y : E) : F :=
  ∫ t : ℝ in (0 : ℝ)..1, f (x + L t (y-x))

private def terms (L : ℝ → E →L[ℂ] E) (p : FormalMultilinearSeries ℂ E F) (n : ℕ) (t : ℝ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F :=
  (p n).compContinuousLinearMap fun _ => L t

def coefficients (L : ℝ → E →L[ℂ] E) (p : FormalMultilinearSeries ℂ E F) :
    FormalMultilinearSeries ℂ E F :=
  fun n => ∫ t : ℝ in (0 : ℝ)..1, terms L p n t

private theorem time_mem {t : ℝ} (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
  rw [uIoc_of_le zero_le_one] at ht
  exact ⟨le_of_lt ht.1,ht.2⟩

private theorem terms_continuous (L : ℝ → E →L[ℂ] E) (hL : Continuous L)
    (p : FormalMultilinearSeries ℂ E F) (n : ℕ) : Continuous (terms L p n) := by
  let T := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℂ
    (fun _ : Fin n => E) (fun _ : Fin n => E) F
  have hc : Continuous (fun t : ℝ => fun _ : Fin n => L t) := continuous_pi fun _ => hL
  exact (T.coe_continuous.comp hc).clm_apply continuous_const

private def evaluate {n : ℕ} (v : Fin n → E) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => E) F →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun g => g v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i : Fin n, ‖v i‖) (fun g => by
      rw [mul_comm]
      exact g.le_opNorm v)

private theorem evaluate_coefficients (L : ℝ → E →L[ℂ] E) (hL : Continuous L)
    (p : FormalMultilinearSeries ℂ E F) (n : ℕ) (v : Fin n → E) :
    coefficients L p n v = ∫ t : ℝ in (0 : ℝ)..1, p n (fun i => L t (v i)) := by
  let A := evaluate (F := F) v
  have ht : IntervalIntegrable (terms L p n) volume 0 1 :=
    (terms_continuous L hL p n).intervalIntegrable 0 1
  change A (∫ t : ℝ in (0 : ℝ)..1, terms L p n t) = _
  rw [← A.intervalIntegral_comp_comm ht]
  rfl

/-- Averaging a holomorphic function along continuous complex-linear
contractions fixes its center and preserves its local analytic power series. -/
theorem hasFPowerSeriesOnBall (L : ℝ → E →L[ℂ] E) (hL : Continuous L)
    (hcontract : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1)
    {f : E → F} {p : FormalMultilinearSeries ℂ E F} {x : E} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p x r) :
    HasFPowerSeriesOnBall (average L f x) (coefficients L p) x r := by
  have hc (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖terms L p n t‖ ≤ ‖p n‖ := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le (p n)
      (fun _ => L t)).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hcontract t ht))
  have hnorm (n : ℕ) : ‖coefficients L p n‖ ≤ ‖p n‖ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := terms L p n) (a := 0) (b := 1) (C := ‖p n‖) (fun t ht => hc n t (time_mem ht))
    simpa only [coefficients,sub_zero,abs_one,mul_one] using h
  refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm),hp.r_pos,?_⟩
  intro y hy
  have hy' : ‖y‖ₑ < r := by simpa only [Metric.mem_eball, edist_zero_right] using hy
  let B (n : ℕ) := ‖p n‖ * ‖y‖ ^ n
  have hB : Summable B := p.summable_norm_mul_pow (r := ‖y‖₊) (hy'.trans_le hp.r_le)
  let taylor (n : ℕ) (t : ℝ) := p n (fun _ => L t y)
  have hsum : HasSum (fun n => ∫ t : ℝ in (0 : ℝ)..1, taylor n t)
      (∫ t : ℝ in (0 : ℝ)..1, f (x + L t y)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => B n) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro n
      exact ((evaluate (F := F) (fun _ : Fin n => y)).continuous.comp
        (terms_continuous L hL p n)).aestronglyMeasurable
    · intro n
      apply Filter.Eventually.of_forall
      intro t ht
      have hb : ‖L t y‖ ≤ ‖y‖ :=
        ((L t).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (hcontract t (time_mem ht)))
      have he := (p n).le_opNorm (fun _ => L t y)
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
      exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) (norm_nonneg _))
    · exact Filter.Eventually.of_forall (fun _ _ => hB)
    · apply Filter.Eventually.of_forall
      intro t ht
      have hb : ‖L t y‖ ≤ ‖y‖ :=
        ((L t).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (hcontract t (time_mem ht)))
      have hmem : L t y ∈ eball (0 : E) r := by
        simpa only [Metric.mem_eball,edist_zero_right] using (enorm_le_iff_norm_le.2 hb).trans_lt hy'
      exact hp.hasSum hmem
  have he : (fun n => coefficients L p n (fun _ => y)) =
      fun n => ∫ t : ℝ in (0 : ℝ)..1, taylor n t := funext fun n =>
    evaluate_coefficients L hL p n (fun _ => y)
  rw [he, average, add_sub_cancel_left]
  exact hsum

#print axioms hasFPowerSeriesOnBall

end CodexAIGC.AnalyticContractionAverage
