import CodexAIGCDlogProductRule
import CodexAIGCComplexDlogClosed
import Mathlib.Analysis.Analytic.Constructions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.AnalyticDlog

open ContinuousAlternatingMap DlogProductRule

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem pow (q : E → ℂ) (z : E) (hq : AnalyticAt ℂ q z) (hn : q z ≠ 0) (n : ℕ) :
    value (fun w => q w ^ n) z = n • value q z := by
  induction n with
  | zero =>
    ext v
    simp [apply_value]
  | succ n ih =>
    simp only [pow_succ]
    rw [DlogProductRule.mul (fun w => q w ^ n) q z (hq.pow n).differentiableAt
      hq.differentiableAt (pow_ne_zero n hn) hn, ih, succ_nsmul]

theorem prod {ι : Type} (s : Finset ι) (q : ι → E → ℂ) (z : E)
    (ha : ∀ i ∈ s, AnalyticAt ℂ (q i) z) (hn : ∀ i ∈ s, q i z ≠ 0) :
    value (fun w => ∏ i ∈ s, q i w) z = ∑ i ∈ s, value (q i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v
    simp [apply_value]
  | insert i s hi ih =>
    have ha' (j : ι) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hn' (j : ι) (hj : j ∈ s) := hn j (Finset.mem_insert_of_mem hj)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [DlogProductRule.mul (q i) (fun w => ∏ j ∈ s, q j w) z
      (ha i (Finset.mem_insert_self _ _)).differentiableAt
      (s.analyticAt_fun_prod ha').differentiableAt (hn i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr hn'), ih ha' hn']

theorem closed [FiniteDimensional ℂ E] (q : E → ℂ) (z : E)
    (hq : AnalyticAt ℂ q z) (hn : q z ≠ 0) :
    extDeriv (value q) z = 0 := by
  let a := fun w => RightWedgeAlternatize.one (fderiv ℂ q w)
  have ha (w : E) : a w = extDeriv (fun t =>
      ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) (q t)) w :=
    (extDeriv_constOfIsEmpty (𝕜 := ℂ) q w).symm
  have hqa : AnalyticAt ℂ (fun t =>
      ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) (q t)) z :=
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ E ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hq
  have hda : extDeriv a z = 0 := by
    rw [show a = extDeriv (fun t => ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) (q t))
      from funext ha]
    exact extDeriv_extDeriv_apply (hqa.contDiffAt (n := ⊤)) le_top
  have hAa : AnalyticAt ℂ a z := by
    rw [show a = extDeriv (fun t => ContinuousAlternatingMap.constOfIsEmpty ℂ E (Fin 0) (q t))
      from funext ha]
    exact (alternatizeUncurryFinCLM ℂ E ℂ).analyticAt _ |>.comp hqa.fderiv
  have hi : HasFDerivAt (fun w => (q w)⁻¹) ((-(q z ^ 2)⁻¹) • fderiv ℂ q z) z := by
    have h := (hasFDerivAt_inv hn).comp z hq.differentiableAt.hasFDerivAt
    have he : ((ContinuousLinearMap.toSpanSingleton ℂ (-(q z ^ 2)⁻¹)).comp (fderiv ℂ q z)) =
        (-(q z ^ 2)⁻¹) • fderiv ℂ q z := by
      apply ContinuousLinearMap.ext
      intro v
      change fderiv ℂ q z v * (-(q z ^ 2)⁻¹) = -(q z ^ 2)⁻¹ * fderiv ℂ q z v
      exact mul_comm _ _
    rw [he] at h
    exact h
  change extDeriv (fun w => (q w)⁻¹ • a w) z = 0
  rw [ScalarWedgeDifferential.product _ _ _ hi.differentiableAt hAa.differentiableAt,
    hda, smul_zero, add_zero, hi.fderiv]
  exact ComplexDlogClosed.rank_one _ _

end CodexAIGC.AnalyticDlog

#print axioms CodexAIGC.AnalyticDlog.prod
#print axioms CodexAIGC.AnalyticDlog.closed
