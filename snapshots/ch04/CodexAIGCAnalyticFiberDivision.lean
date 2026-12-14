import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.NormalForm

noncomputable section
set_option autoImplicit false

open Filter Set
open scoped Topology

namespace CodexAIGC.ComplexAnalysis

/-- A holomorphic function vanishing at the zeros of a second holomorphic
function divides by it after raising the numerator to a uniform power,
provided that the denominator has bounded order. -/
theorem exists_analytic_quotient_of_order_bound {U : Set ℂ} {f g : ℂ → ℂ} (n : ℕ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hbound : ∀ z ∈ U, analyticOrderAt f z ≤ (n : ℕ∞))
    (hzero : ∀ z ∈ U, f z = 0 → g z = 0) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q U ∧ ∀ z ∈ U, f z * q z = g z ^ n := by
  let h : ℂ → ℂ := g ^ n / f
  have hm : MeromorphicOn h U := (hg.meromorphicOn.pow n).div hf.meromorphicOn
  let q := toMeromorphicNFOn h U
  have hq : AnalyticOnNhd ℂ q U := by
    intro z hz
    apply (meromorphicNFOn_toMeromorphicNFOn h U hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_toMeromorphicNFOn hm hz]
    change 0 ≤ meromorphicOrderAt (g ^ n / f) z
    rw [meromorphicOrderAt_div ((hg z hz).pow n).meromorphicAt (hf z hz).meromorphicAt,
      ((hg z hz).pow n).meromorphicOrderAt_eq, (hf z hz).meromorphicOrderAt_eq]
    have ho : analyticOrderAt f z ≤ analyticOrderAt (g ^ n) z := by
      by_cases hfz : f z = 0
      · have hgo : (1 : ℕ∞) ≤ analyticOrderAt g z := by
          apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 1) (hg z hz)).2
          intro i hi
          have : i = 0 := by omega
          subst i
          simpa using hzero z hz hfz
        calc
          analyticOrderAt f z ≤ (n : ℕ∞) := hbound z hz
          _ = n • (1 : ℕ∞) := by simp [nsmul_eq_mul]
          _ ≤ n • analyticOrderAt g z := nsmul_le_nsmul_right hgo n
          _ = analyticOrderAt (g ^ n) z := (analyticOrderAt_pow (hg z hz) n).symm
      · rw [(hf z hz).analyticOrderAt_eq_zero.mpr hfz]
        exact bot_le
    have hle := ENat.map_natCast_strictMono (α := ℤ) |>.monotone ho
    obtain ⟨m, hm'⟩ := ENat.ne_top_iff_exists.mp
      (ne_of_lt ((hbound z hz).trans_lt (by simp)))
    rw [← hm'] at hle ⊢
    by_cases htop : analyticOrderAt (g ^ n) z = ⊤
    · simp [htop]
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk] at hle ⊢
      change (↑(m : ℤ) : WithTop ℤ) ≤ ↑(k : ℤ) at hle
      change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑((k : ℤ) - (m : ℤ))
      exact WithTop.coe_le_coe.mpr (sub_nonneg.mpr (WithTop.coe_le_coe.mp hle))
  refine ⟨q, hq, ?_⟩
  intro z hz
  by_cases hfz : f z = 0
  · have hn : n ≠ 0 := by
      intro hn
      subst n
      exact ((hf z hz).analyticOrderAt_eq_zero.mp (le_antisymm (hbound z hz) bot_le)) hfz
    rw [hfz, zero_mul, hzero z hz hfz, zero_pow hn]
  · have hh : AnalyticAt ℂ h z := ((hg z hz).pow n).div (hf z hz) hfz
    have he := (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hm hz).eq_of_nhds
    change q z = toMeromorphicNFAt h z z at he
    rw [toMeromorphicNFAt_eq_self.mpr hh.meromorphicNFAt] at he
    rw [he]
    change f z * (g z ^ n / f z) = _
    exact mul_div_cancel₀ _ hfz

#print axioms exists_analytic_quotient_of_order_bound

end CodexAIGC.ComplexAnalysis
