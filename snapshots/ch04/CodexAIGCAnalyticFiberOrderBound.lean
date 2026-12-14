import CodexAIGCAnalyticZeroLines
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Order

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology ContDiff

namespace CodexAIGC.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem iteratedDeriv_line (n : ℕ) {f : E → ℂ} (x v : E) (w : ℂ)
    (hf : AnalyticAt ℂ f (x + w • v)) :
    iteratedDeriv n (fun z : ℂ => f (x + z • v)) w =
      iteratedFDeriv ℂ n f (x + w • v) (fun _ => v) := by
  let L : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  let g : E → ℂ := fun z => f (x + z)
  have hg : AnalyticAt ℂ g (L w) :=
    AnalyticAt.comp (f := fun z : E => x + z) hf (analyticAt_const.add analyticAt_id)
  obtain ⟨a, r, ha⟩ := hg
  have hc := ha.compContinuousLinearMap (u := L)
  change iteratedDeriv n (g ∘ L) w = iteratedFDeriv ℂ n f (x + L w) (fun _ => v)
  rw [iteratedDeriv_eq_iteratedFDeriv, hc.iteratedFDeriv_eq_sum_of_completeSpace,
    ← iteratedFDeriv_comp_add_left (f := f) n x (L w)]
  change _ = iteratedFDeriv ℂ n g (L w) (fun _ => v)
  rw [ha.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [FormalMultilinearSeries.compContinuousLinearMap, L]

/-- Near a zero of a nontrivial holomorphic germ, one fixed line direction
gives a uniform bound on the orders of the nearby one-variable germs. -/
theorem exists_fiber_order_bound {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hzero : f p = 0) (hn : ¬ ∀ᶠ v in 𝓝 p, f v = 0) :
    ∃ v : E, v ≠ 0 ∧ ∃ n : ℕ, ∀ᶠ y : E × ℂ in 𝓝 (p, 0),
      AnalyticAt ℂ (fun z : ℂ => f (y.1 + z • v)) y.2 ∧
        analyticOrderAt (fun z : ℂ => f (y.1 + z • v)) y.2 ≤ (n : ℕ∞) := by
  obtain ⟨v, hv, hvn⟩ := exists_line_of_analytic_zero_not_eventually_zero hf hzero hn
  let line (x : E) (z : ℂ) := x + z • v
  have hline (x : E) (z : ℂ) (h : AnalyticAt ℂ f (line x z)) :
      AnalyticAt ℂ (fun w : ℂ => f (line x w)) z :=
    h.comp (f := line x) (analyticAt_const.add
      (((ContinuousLinearMap.id ℂ ℂ).smulRight v).analyticAt z))
  have hp : line p 0 = p := by simp [line]
  have hpA := hline p 0 (hp.symm ▸ hf)
  have hpO : analyticOrderAt (fun z : ℂ => f (line p z)) 0 ≠ ⊤ :=
    fun he => hvn (analyticOrderAt_eq_top.mp he)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hpO
  have hdn := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hpA).mp hn.symm).2
  let D (x : E) := iteratedFDeriv ℂ n f x (fun _ => v)
  have hDp : D p ≠ 0 := by
    have hf0 : AnalyticAt ℂ f (p + (0 : ℂ) • v) := by simpa using hf
    rw [iteratedDeriv_line n p v 0 hf0] at hdn
    simpa only [zero_smul, add_zero] using hdn
  have hDc : ContinuousAt D p :=
    (continuous_eval_const (fun _ : Fin n => v)).continuousAt.comp
      (hf.contDiffAt.differentiableAt_iteratedFDeriv (n := ω) (by simp)).continuousAt
  have hmap : ContinuousAt (fun y : E × ℂ => line y.1 y.2) (p, 0) :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).continuousAt
  refine ⟨v, hv, n, ?_⟩
  have heA := hmap.tendsto.eventually (hp.symm ▸ hf.eventually_analyticAt)
  have heD := hmap.tendsto.eventually (hp.symm ▸ hDc.eventually_ne hDp)
  filter_upwards [heA, heD] with y hAy hDy
  have ha := hline y.1 y.2 hAy
  refine ⟨ha, ?_⟩
  by_contra h
  let ord := analyticOrderAt (fun z : ℂ => f (line y.1 z)) y.2
  have hord : ((n + 1 : ℕ) : ℕ∞) ≤ ord := by
    by_cases ht : ord = ⊤
    · simp [ht]
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp ht
      change ¬ ord ≤ (n : ℕ∞) at h
      rw [← hk] at h ⊢
      exact ENat.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_not_ge
        (fun hk => h (ENat.coe_le_coe.mpr hk))))
  have heq := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp
    hord n (Nat.lt_succ_self n)
  rw [iteratedDeriv_line n y.1 v y.2 hAy] at heq
  exact hDy heq

#print axioms exists_fiber_order_bound

end CodexAIGC.ComplexAnalysis
