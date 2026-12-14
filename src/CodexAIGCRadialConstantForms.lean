import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Prepared/unverified. The genuine radial integral and exterior derivative
for constant positive-degree forms. This is a small analytic/algebraic base
case, not the general Poincaré homotopy identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open ContinuousAlternatingMap
open scoped Interval
namespace CodexAIGC.MixedHodge.RadialForms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Insertion of the radial vector x, with the genuine positive-degree factor. -/
def constantPrimitive (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    E [⋀^Fin n]→L[ℝ] F := ((n + 1 : ℕ) : ℝ)⁻¹ • ω.curryLeft x

lemma extDeriv_constantPrimitive (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    extDeriv (constantPrimitive ω) x = ω := by
  change alternatizeUncurryFin
    (fderiv ℝ (((((n + 1 : ℕ) : ℝ)⁻¹) • ω.curryLeft) : E →L[ℝ] E [⋀^Fin n]→L[ℝ] F) x) = ω
  rw [ContinuousLinearMap.fderiv, alternatizeUncurryFin_smul,
    alternatizeUncurryFin_curryLeft, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [inv_mul_cancel₀ hn, one_smul]

variable [CompleteSpace F]

/-- It is exactly the actual Bochner radial integral, including at t=0. -/
lemma constantPrimitive_eq_radial_integral (ω : E [⋀^Fin (n + 1)]→L[ℝ] F) (x : E) :
    constantPrimitive ω x = ∫ t : ℝ in 0..1, t ^ n • ω.curryLeft x := by
  rw [intervalIntegral.integral_smul_const, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_div]
  simp only [constantPrimitive, Nat.cast_add, Nat.cast_one]

end CodexAIGC.MixedHodge.RadialForms


