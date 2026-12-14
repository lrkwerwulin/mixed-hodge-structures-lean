import CodexAIGCSl2UnipotentGeneration
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Actual matrix identities used to derive the Lie brackets of a
differentiable group representation, rather than assume those brackets. -/
noncomputable section
namespace CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel

def weylGroupElement : RealSl2Group :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

theorem weylGroupElement_eq_word :
    weylGroupElement = upperUnipotent (-1) * lowerUnipotent 1 * upperUnipotent (-1) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weylGroupElement, upperUnipotent, lowerUnipotent,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem upperUnipotent_weyl_conjugate (t : ℝ) :
    upperUnipotent t = weylGroupElement * lowerUnipotent (-t) * weylGroupElement⁻¹ := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [weylGroupElement, upperUnipotent, lowerUnipotent,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

def cartanGroupCurve (t : ℝ) : RealSl2Group :=
  diagonalSl2 (Real.exp (-t)) (Real.exp_ne_zero _)

@[simp] theorem cartanGroupCurve_zero : cartanGroupCurve 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cartanGroupCurve, diagonalSl2]

theorem cartanGroupCurve_add (s t : ℝ) :
    cartanGroupCurve (s + t) = cartanGroupCurve s * cartanGroupCurve t := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanGroupCurve, diagonalSl2, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]

theorem cartan_lower_relation (s t : ℝ) :
    cartanGroupCurve t * lowerUnipotent s =
      lowerUnipotent (Real.exp (2 * t) * s) * cartanGroupCurve t := by
  have he : Real.exp (2 * t) = Real.exp t * Real.exp t := by
    rw [show 2 * t = t + t by ring, Real.exp_add]
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanGroupCurve, diagonalSl2, lowerUnipotent,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_neg, he]
  all_goals field_simp

theorem cartan_upper_relation (s t : ℝ) :
    cartanGroupCurve t * upperUnipotent s =
      upperUnipotent (Real.exp (-2 * t) * s) * cartanGroupCurve t := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanGroupCurve, diagonalSl2, upperUnipotent,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_neg]
  all_goals rw [show 2 * t = t + t by ring, Real.exp_add]
  all_goals field_simp

theorem lower_upper_gauss_relation (s t : ℝ) (hq : 1 + s * t ≠ 0) :
    lowerUnipotent s * upperUnipotent t =
      upperUnipotent (t / (1 + s * t)) *
        diagonalSl2 ((1 + s * t)⁻¹) (inv_ne_zero hq) *
          lowerUnipotent (s / (1 + s * t)) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalSl2, lowerUnipotent, upperUnipotent,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hq, show 1 + t * s ≠ 0 by simpa [mul_comm] using hq]
  all_goals ring

theorem diagonalSl2_inv_eq_cartan_log (q : ℝ) (hq : 0 < q) :
    diagonalSl2 q⁻¹ (inv_ne_zero (ne_of_gt hq)) = cartanGroupCurve (Real.log q) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanGroupCurve, diagonalSl2, Real.exp_neg, Real.exp_log hq]

end CodexAIGC.MixedHodge.Sl2Lefschetz.PolynomialModel
