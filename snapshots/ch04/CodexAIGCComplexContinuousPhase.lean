import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ComplexContinuousPhase

open Set

local notation "𝕋" => AddCircle (1 : ℝ)

private def unit (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨NormedSpace.normalize z,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩

/-- The phase of a nonzero complex number in the same circle used for
the winding class on punctured polydisks. -/
def phase (z : ℂ) (hz : z ≠ 0) : 𝕋 :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (unit z hz)

private theorem toCircle_phase (z : ℂ) (hz : z ≠ 0) :
    AddCircle.toCircle (phase z hz) = unit z hz := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact (AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply _

theorem phase_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z * w) (mul_ne_zero hz hw) = phase z hz + phase w hw := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [AddCircle.toCircle_add, toCircle_phase, toCircle_phase, toCircle_phase]
  apply Circle.ext
  change NormedSpace.normalize (z * w) =
    NormedSpace.normalize z * NormedSpace.normalize w
  simp only [NormedSpace.normalize, norm_mul, mul_inv_rev, Algebra.smul_def, map_mul]
  ring

theorem phase_one : phase 1 one_ne_zero = 0 := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_phase, AddCircle.toCircle_zero]
  exact Circle.ext (NormedSpace.normalize_eq_self_of_norm_eq_one (norm_one : ‖(1 : ℂ)‖ = 1))

theorem continuous_phase : Continuous (fun z : {z : ℂ // z ≠ 0} => phase z.val z.property) := by
  have h : Continuous (fun z : {z : ℂ // z ≠ 0} => (‖z.val‖⁻¹ : ℝ) • z.val) :=
    (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property)).smul
      continuous_subtype_val
  exact (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp (h.subtype_mk _)

/-- The phase of an exponential has the displayed real lift. -/
theorem phase_exp (z : ℂ) :
    phase (Complex.exp z) (Complex.exp_ne_zero z) =
      ((z.im / (2 * Real.pi) : ℝ) : 𝕋) := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_phase, AddCircle.toCircle_apply_mk, div_one]
  have hb : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [mul_div_cancel₀ _ hb]
  apply Circle.ext
  change NormedSpace.normalize (Complex.exp z) = (Circle.exp z.im : ℂ)
  have h : Complex.exp z = (Real.exp z.re : ℝ) • (Circle.exp z.im : ℂ) := by
    rw [Algebra.smul_def, Circle.coe_exp]
    change Complex.exp z = (Real.exp z.re : ℂ) * Complex.exp (z.im * Complex.I)
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [h, NormedSpace.normalize_smul_of_pos (Real.exp_pos _),
    NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)]

#print axioms phase_mul
#print axioms continuous_phase
#print axioms phase_exp

end CodexAIGC.ComplexContinuousPhase
