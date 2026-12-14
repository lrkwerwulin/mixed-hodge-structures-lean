import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false

open Filter Metric ContinuousLinearMap
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A nonzero analytic germ has a nonzero iterated Fréchet derivative. -/
theorem exists_iteratedFDeriv_ne_zero_of_not_eventually_zero {f : E → ℂ} {p : E}
    (hf : AnalyticAt ℂ f p) (hn : ¬ ∀ᶠ x in 𝓝 p, f x = 0) :
    ∃ n, iteratedFDeriv ℂ n f p ≠ 0 := by
  by_contra! h
  obtain ⟨s, r, hs⟩ := hf
  apply hn
  filter_upwards [Metric.eball_mem_nhds p hs.r_pos] with x hx
  have hy : x - p ∈ Metric.eball 0 r := by
    simpa only [Metric.mem_eball, edist_dist, dist_eq_norm, sub_zero] using hx
  have hsum : HasSum (fun _ : ℕ => (0 : ℂ)) (f (p + (x-p))) := by
    simpa only [h, ContinuousMultilinearMap.zero_apply, smul_zero] using
      hs.hasSum_iteratedFDeriv hy
  have hx' : p + (x-p) = x := by abel
  rw [hx'] at hsum
  exact hsum.unique hasSum_zero

/-- A nontrivial analytic zero locus contains a zero at which the entire
local zero locus lies on the vanishing set of a scalar analytic function
with nonzero differential. -/
theorem exists_regular_function_vanishing_on_analytic_zero_set
    {f : E → ℂ} {U : Set E} {p : E}
    (hU : AnalyticOnNhd ℂ f U) (hp : p ∈ U) (hzero : f p = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 p, f x = 0) :
    ∃ q ∈ U, f q = 0 ∧ ∃ g : E → ℂ,
      AnalyticAt ℂ g q ∧ fderiv ℂ g q ≠ 0 ∧ ∀ y ∈ U, f y = 0 → g y = 0 := by
  classical
  let P : ℕ → Prop := fun n => ∃ q ∈ U, f q = 0 ∧ iteratedFDeriv ℂ n f q ≠ 0
  have hex : ∃ n, P n := by
    obtain ⟨n, hn⟩ := exists_iteratedFDeriv_ne_zero_of_not_eventually_zero (hU p hp) hn
    exact ⟨n, p, hp, hzero, hn⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h
    have h' : P 0 := h ▸ hk
    obtain ⟨q, _, hq, hd⟩ := h'
    apply hd
    ext v
    exact hq
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hk' : P (n+1) := Eq.mp (congrArg P he) hk
  obtain ⟨q, hqU, hq, hd⟩ := hk'
  have hm : ∃ m : Fin (n+1) → E, iteratedFDeriv ℂ (n+1) f q m ≠ 0 := by
    by_contra! h
    exact hd (ContinuousMultilinearMap.ext h)
  obtain ⟨m, hm⟩ := hm
  let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => E) ℂ (Fin.tail m)
  let g : E → ℂ := ev ∘ (iteratedFDeriv ℂ n f)
  have han := hU.iteratedFDeriv n q hqU
  have hg : AnalyticAt ℂ g q := (ev.analyticAt _).comp han
  have hgd : fderiv ℂ g q = ev.comp (fderiv ℂ (iteratedFDeriv ℂ n f) q) :=
    (ev.hasFDerivAt.comp q han.differentiableAt.hasFDerivAt).fderiv
  have hgd0 : fderiv ℂ g q (m 0) = iteratedFDeriv ℂ (n+1) f q m := by
    rw [hgd, iteratedFDeriv_succ_apply_left]
    rfl
  have hg0 : fderiv ℂ g q ≠ 0 := by
    intro h
    apply hm
    rw [← hgd0, h]
    rfl
  refine ⟨q, hqU, hq, g, hg, hg0, ?_⟩
  intro y hyU hy
  have hlt : n < k := by omega
  have hy' : iteratedFDeriv ℂ n f y = 0 := by
    by_contra h
    exact (Nat.find_min hex hlt) ⟨y, hyU, hy, h⟩
  change ev (iteratedFDeriv ℂ n f y) = 0
  rw [hy', map_zero]

#print axioms exists_iteratedFDeriv_ne_zero_of_not_eventually_zero
#print axioms exists_regular_function_vanishing_on_analytic_zero_set

end CodexAIGC.ComplexAnalysis
