import CodexAIGCLogarithmicCoordinateFrame
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.LogarithmicPrimitiveDerivative

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame

variable {d p : ℕ}

/-- Subtracting the exterior derivative of a holomorphic primitive
preserves the derivative on the original punctured chart. -/
theorem derivative_subtract {a : E d → Form d (p+1)} {b : E d → Form d p} {z : E d}
    (ha : AnalyticAt ℂ a z) (hb : AnalyticAt ℂ b z) :
    extDeriv (fun x => a x - extDeriv b x) z = extDeriv a z := by
  let R := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := p) ℂ (E d) ℂ
  have hDb : AnalyticAt ℂ (extDeriv b) z := by
    change AnalyticAt ℂ (fun x => R (fderiv ℂ b x)) z
    exact (R.analyticAt (fderiv ℂ b z)).comp (f := fderiv ℂ b) hb.fderiv
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := p+1) ℂ (E d) ℂ
  have hlinear : extDeriv (a - extDeriv b) z = extDeriv a z - extDeriv (extDeriv b) z := by
    change L (fderiv ℂ (a - extDeriv b) z) = L (fderiv ℂ a z) - L (fderiv ℂ (extDeriv b) z)
    rw [fderiv_sub ha.differentiableAt hDb.differentiableAt, map_sub]
  change extDeriv (a - extDeriv b) z = extDeriv a z
  rw [hlinear, extDeriv_extDeriv_apply (hb.contDiffAt (n := ⊤)) le_top, sub_zero]

theorem derivative_zero : extDeriv (0 : E d → Form d p) = 0 := by
  funext z
  simpa only [zero_smul,Pi.zero_apply] using
    (extDeriv_smul (x := z) (0 : ℂ) (0 : E d → Form d p))

#print axioms derivative_subtract
#print axioms derivative_zero

end CodexAIGC.LogarithmicPrimitiveDerivative
