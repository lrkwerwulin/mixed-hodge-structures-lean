/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in CodexAIGC.UpstreamFlatPotentials.LICENSE.
The three component/taming proofs are adapted from
zblore/csd-lean4, revision 46cdff1c9241cb5656a9d98cce28ef77770f5cec,
ProjectiveSpaceFubiniStudySymplectic.lean. The book normalization and
the connection to the complete real-(1,1) carrier are local additions.
-/
import CodexAIGCUpstreamFlatKahlerPluriharmonic
import CodexAIGCVoisinCh03HermitianCorrespondence
import CodexAIGCVoisinCh03BilinearTwoForms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Lemma 3.16's genuine affine-chart calculation. The sign and π
normalization are those of Voisin. Global descent to the projective
manifold and the comparison with the Chern form are separate obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Kahler

namespace CodexAIGC.Voisin.Ch03

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem metric_fundamental_i_bracket (x v : E) :
    metric x v * fundamentalForm x (complexStructure v) -
      metric x (complexStructure v) * fundamentalForm x v = Complex.normSq (inner ℂ x v) := by
  have h1 : fundamentalForm x (complexStructure v) = metric x v :=
    (metric_eq_fundamentalForm_complexStructure x v).symm
  have h2 : metric x (complexStructure v) = -fundamentalForm x v := by
    rw [metric_eq_fundamentalForm_complexStructure,complexStructure_involutive]
    simp [fundamentalForm,inner_neg_right]
  rw [h1,h2]
  simp only [metric,fundamentalForm,Complex.normSq_apply]
  ring

theorem fsChartForm_i_pair (x v : E) :
    fsChartForm x ![v,complexStructure v] =
      -4 * (1+‖x‖^2)⁻¹^2 * ((1+‖x‖^2)*‖v‖^2 - Complex.normSq (inner ℂ x v)) := by
  rw [fsChartForm_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [fundamentalForm_complexStructure_self,metric_fundamental_i_bracket]
  have h : (1+‖x‖^2) ≠ 0 := by positivity
  field_simp

theorem fsChartForm_i_pair_negative (x : E) {v : E} (hv : v ≠ 0) :
    fsChartForm x ![v,complexStructure v] < 0 := by
  rw [fsChartForm_i_pair]
  have hv' : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) 2
  have hcs : Complex.normSq (inner ℂ x v) ≤ ‖x‖^2*‖v‖^2 := by
    rw [Complex.normSq_eq_norm_sq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x v) 2
  have hpos : 0 < (1+‖x‖^2)*‖v‖^2 - Complex.normSq (inner ℂ x v) := by nlinarith
  have hinv : 0 < (1+‖x‖^2)⁻¹^2 := by positivity
  have := mul_pos hinv hpos
  linarith

def fubiniStudyChartForm (x : E) : E [⋀^Fin 2]→L[ℝ] ℝ :=
  (-(4*Real.pi)⁻¹ : ℝ) • fsChartForm x

theorem fubiniStudyChart_positive (x : E) {v : E} (hv : v ≠ 0) :
    0 < fubiniStudyChartForm x ![v,Complex.I • v] := by
  change 0 < (-(4*Real.pi)⁻¹) * fsChartForm x ![v,complexStructure v]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr (by positivity)))
    (fsChartForm_i_pair_negative x hv)

theorem fubiniStudyChart_closed : extDeriv (fubiniStudyChartForm (E := E)) = 0 := by
  funext x
  change extDeriv ((-(4*Real.pi)⁻¹ : ℝ) • (fsChartForm (E := E))) x = 0
  rw [extDeriv_fun_smul]
  have h := congrFun (extDeriv_fsChartForm (E := E)) x
  rw [h]
  simp only [Pi.zero_apply,smul_zero]

theorem fubiniStudyChart_i_invariant (x u v : E) :
    fubiniStudyChartForm x ![Complex.I • u,Complex.I • v] = fubiniStudyChartForm x ![u,v] := by
  have hm (w : E) : metric x (complexStructure w) = -fundamentalForm x w := by
    rw [metric_eq_fundamentalForm_complexStructure,complexStructure_involutive]
    simp [fundamentalForm,inner_neg_right]
  have hf (w : E) : fundamentalForm x (complexStructure w) = metric x w :=
    (metric_eq_fundamentalForm_complexStructure x w).symm
  change (-(4*Real.pi)⁻¹) * fsChartForm x ![complexStructure u,complexStructure v] =
    (-(4*Real.pi)⁻¹) * fsChartForm x ![u,v]
  rw [fsChartForm_apply,fsChartForm_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,fundamentalForm_complexStructure,hm,hf]
  ring

def fubiniStudyChartOneOne (x : E) : RealOneOneForm E where
  form := alternatingToBilinear (fubiniStudyChartForm x).toAlternatingMap
  skew u v := by
    change fubiniStudyChartForm x ![u,v] = -fubiniStudyChartForm x ![v,u]
    simpa only [twoFormBilinear_apply] using twoFormBilinear_skew (fubiniStudyChartForm x) u v
  invariant := fubiniStudyChart_i_invariant x

theorem fubiniStudyChartOneOne_positive (x : E) : (fubiniStudyChartOneOne x).Positive :=
  fun _ hv => fubiniStudyChart_positive x hv

end CodexAIGC.Voisin.Ch03
