import CodexAIGCAnalyticContractionAverage
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

noncomputable section
set_option autoImplicit false

open MeasureTheory Metric Set
open scoped ENNReal

namespace CodexAIGC.AnalyticCoordinatePrimitive

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def parameterProjection : E × ℂ →L[ℂ] E × ℂ :=
  (ContinuousLinearMap.fst ℂ E ℂ).prod 0

private def variableProjection : E × ℂ →L[ℂ] E × ℂ :=
  (0 : E × ℂ →L[ℂ] E).prod (ContinuousLinearMap.snd ℂ E ℂ)

private def contraction (t : ℝ) : E × ℂ →L[ℂ] E × ℂ :=
  parameterProjection + (t : ℂ) • variableProjection

private theorem contraction_apply (t : ℝ) (x : E × ℂ) :
    contraction t x = (x.1, (t : ℂ) * x.2) := by
  simp [contraction, parameterProjection, variableProjection, smul_eq_mul]

private theorem contraction_continuous : Continuous (contraction (E := E)) :=
  continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

private theorem contraction_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖contraction (E := E) t‖ ≤ 1 := by
  let L : E × ℂ →L[ℂ] E × ℂ := contraction t
  refine L.opNorm_le_bound (M := 1) zero_le_one ?_
  intro x
  change ‖contraction t x‖ ≤ 1 * ‖x‖
  simp only [contraction_apply, Prod.norm_def,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, one_mul]
  exact max_le (le_max_left _ _)
    ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (le_max_right _ _))

def primitive (f : E × ℂ → ℂ) (w₀ : ℂ) (a : E × ℂ) : ℂ :=
  (a.2 - w₀) * ∫ t : ℝ in (0 : ℝ)..1, f (a.1, w₀ + (t : ℂ) * (a.2 - w₀))

set_option maxHeartbeats 1000000 in
/-- The coordinate segment integral is jointly analytic in its endpoint and
parameters on a ball where the integrand has a power series. -/
theorem analyticOnNhd_eball {f : E × ℂ → ℂ} {p : E} {w₀ : ℂ}
    {q : FormalMultilinearSeries ℂ (E × ℂ) ℂ} {r : ℝ≥0∞}
    (hq : HasFPowerSeriesOnBall f q (p,w₀) r) :
    AnalyticOnNhd ℂ (primitive (E := E) f w₀) (eball (p,w₀) r) := by
  let L : ℝ → E × ℂ →L[ℂ] E × ℂ := contraction
  let A : E × ℂ → ℂ := AnalyticContractionAverage.average (E := E × ℂ) (F := ℂ) L f (p,w₀)
  have hL : Continuous L := contraction_continuous
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖L t‖ ≤ 1 := contraction_norm
  have hA : AnalyticOnNhd ℂ A (eball (p,w₀) r) :=
    (AnalyticContractionAverage.hasFPowerSeriesOnBall (E := E × ℂ) (F := ℂ) L hL hn hq).analyticOnNhd
  have he : A = fun a : E × ℂ =>
      ∫ t : ℝ in (0 : ℝ)..1, f (a.1, w₀ + (t : ℂ) * (a.2 - w₀)) := by
    funext a
    have hpar : p + (a.1 - p) = a.1 := by rw [add_comm, sub_add_cancel]
    simp only [A, L, AnalyticContractionAverage.average, contraction_apply, Prod.mk_add_mk,
      Prod.fst_sub, Prod.snd_sub, hpar]
  rw [he] at hA
  intro a ha
  have hvar : AnalyticAt ℂ (fun x : E × ℂ => x.2) a := analyticAt_snd
  have hbase : AnalyticAt ℂ (fun _ : E × ℂ => w₀) a := analyticAt_const
  exact (hvar.sub hbase).mul (hA a ha)

theorem analyticAt_base {f : E × ℂ → ℂ} {p : E} {w₀ : ℂ}
    (hf : AnalyticAt ℂ f (p,w₀)) : AnalyticAt ℂ (primitive (E := E) f w₀) (p,w₀) := by
  obtain ⟨q,r,hq⟩ := hf
  exact analyticOnNhd_eball hq _ (mem_eball_self hq.r_pos)

#print axioms analyticOnNhd_eball
#print axioms analyticAt_base

end CodexAIGC.AnalyticCoordinatePrimitive
