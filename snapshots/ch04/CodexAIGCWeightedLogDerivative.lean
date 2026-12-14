import CodexAIGCAnalyticMonomialFactor
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false

open Filter ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

private abbrev Coord (d : ℕ) := Fin d → ℂ

private def coordinateProjection {d : ℕ} (i : Fin d) : Coord d →L[ℂ] Coord d :=
  (ContinuousLinearMap.proj i : Coord d →L[ℂ] ℂ).smulRight (Pi.single i 1)

/-- Scale tangent components along the coordinate hyperplanes in the divisor. -/
def logCoordinateScaling {d : ℕ} (S : Finset (Fin d)) (z : Coord d) : Coord d →L[ℂ] Coord d :=
  ∑ i : Fin d, (if i ∈ S then z i else 1) • coordinateProjection i

theorem logCoordinateScaling_apply {d : ℕ} (S : Finset (Fin d)) (z v : Coord d) (i : Fin d) :
    logCoordinateScaling S z v i = (if i ∈ S then z i else 1) * v i := by
  classical
  simp only [logCoordinateScaling, sum_apply, Finset.sum_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [coordinateProjection]
  · intro j _ hj
    simp [coordinateProjection, Pi.single_eq_of_ne (Ne.symm hj)]
  · simp

theorem logCoordinateScaling_analytic {d : ℕ} (S : Finset (Fin d)) (z : Coord d) :
    AnalyticAt ℂ (logCoordinateScaling S) z := by
  unfold logCoordinateScaling
  apply Finset.analyticAt_fun_sum
  intro i _
  by_cases hi : i ∈ S
  · simp only [if_pos hi]
    exact (ContinuousLinearMap.proj i : Coord d →L[ℂ] ℂ).analyticAt z |>.smul analyticAt_const
  · simp only [if_neg hi]
    exact analyticAt_const

private def monomial {d : ℕ} (I : List (Fin d)) (z : Coord d) : ℂ :=
  (I.map (fun i => z i)).prod

private theorem monomial_analytic {d : ℕ} (I : List (Fin d)) (z : Coord d) :
    AnalyticAt ℂ (monomial I) z := by
  induction I with
  | nil => exact analyticAt_const
  | cons i I ih =>
    exact ((ContinuousLinearMap.proj i : Coord d →L[ℂ] ℂ).analyticAt z).mul ih

private theorem fderiv_monomial_scaled {d : ℕ} (S : Finset (Fin d)) (I : List (Fin d))
    (hI : ∀ i ∈ I, i ∈ S) (z v : Coord d) :
    fderiv ℂ (monomial I) z (logCoordinateScaling S z v) =
      monomial I z * (I.map (fun i => v i)).sum := by
  induction I with
  | nil =>
    change fderiv ℂ (fun _ : Coord d => (1 : ℂ)) z (logCoordinateScaling S z v) = 1 * 0
    simp
  | cons i I ih =>
    have hi : i ∈ S := hI i (List.mem_cons_self)
    have htail : ∀ j ∈ I, j ∈ S := fun j hj => hI j (List.mem_cons_of_mem _ hj)
    have hd : DifferentiableAt ℂ (fun w : Coord d => w i) z :=
      ((ContinuousLinearMap.proj i : Coord d →L[ℂ] ℂ).analyticAt z).differentiableAt
    change fderiv ℂ (fun w : Coord d => w i * monomial I w) z (logCoordinateScaling S z v) =
      (z i * monomial I z) * (v i + (I.map (fun j => v j)).sum)
    rw [fderiv_fun_mul hd (monomial_analytic I z).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ih htail]
    have hf : fderiv ℂ (fun w : Coord d => w i) z = ContinuousLinearMap.proj i :=
      (ContinuousLinearMap.proj i : Coord d →L[ℂ] ℂ).fderiv
    rw [hf]
    change z i * (monomial I z * (I.map (fun j => v j)).sum) +
      monomial I z * logCoordinateScaling S z v i = _
    rw [logCoordinateScaling_apply, if_pos hi]
    ring

private def sumProj {d : ℕ} (I : List (Fin d)) : Coord d →L[ℂ] ℂ :=
  (I.map (fun i => ContinuousLinearMap.proj i)).sum

private theorem sumProj_apply {d : ℕ} (I : List (Fin d)) (v : Coord d) :
    sumProj I v = (I.map (fun i => v i)).sum := by
  induction I with
  | nil => simp [sumProj]
  | cons i I ih =>
    exact congrArg (v i + ·) ih

/-- A logarithmic differential of a holomorphic function with zeros only
on the boundary extends after scaling the tangent coordinates. -/
theorem exists_analytic_scaled_log_derivative {d : ℕ} (S : Finset (Fin d))
    {p : Coord d} {f : Coord d → ℂ} (hf : AnalyticAt ℂ f p)
    (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0)
    (hZ : ∀ᶠ z in 𝓝 p, f z = 0 → ∃ i ∈ S, z i = 0) :
    ∃ L : Coord d → Coord d →L[ℂ] ℂ, AnalyticAt ℂ L p ∧
      ∀ᶠ z in 𝓝 p, f z ≠ 0 → ∀ v : Coord d,
        L z v = (f z)⁻¹ * fderiv ℂ f z (logCoordinateScaling S z v) := by
  obtain ⟨I, hI, q, hq, hqp, hE⟩ := exists_monomial_factor_of_zeros S hf hn hZ
  have hI' : ∀ i ∈ I, i ∈ S := fun i hi => (hI i hi).1
  let T (z : Coord d) := (fderiv ℂ q z).comp (logCoordinateScaling S z)
  have hT : AnalyticAt ℂ T p :=
    ((compL ℂ (Coord d) (Coord d) ℂ).analyticAt_bilinear _).comp
      (hq.fderiv.prod (logCoordinateScaling_analytic S p))
  refine ⟨fun z => sumProj I + (q z)⁻¹ • T z,
    analyticAt_const.add ((hq.inv hqp).smul hT), ?_⟩
  have heq : f =ᶠ[𝓝 p] fun z => monomial I z * q z := hE
  filter_upwards [heq, heq.eventuallyEq_nhds, hq.eventually_analyticAt,
    hq.continuousAt.eventually_ne hqp] with z hz hzeq hqz hqn
  intro hfn v
  have hmn : monomial I z ≠ 0 := by
    intro hm
    exact hfn (by rw [hz, hm, zero_mul])
  rw [hzeq.fderiv_eq, fderiv_fun_mul (monomial_analytic I z).differentiableAt hqz.differentiableAt]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, fderiv_monomial_scaled S I hI']
  change sumProj I v + (q z)⁻¹ * fderiv ℂ q z (logCoordinateScaling S z v) =
    (f z)⁻¹ * (monomial I z * fderiv ℂ q z (logCoordinateScaling S z v) +
      q z * (monomial I z * (I.map (fun i => v i)).sum))
  rw [sumProj_apply, hz]
  field_simp
  ring

#print axioms exists_analytic_scaled_log_derivative

end CodexAIGC.ComplexAnalysis
