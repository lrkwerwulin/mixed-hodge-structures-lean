import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false

open scoped ContDiff

namespace CodexAIGC.AnalyticDirectionalDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def applyAt (f : E → F) (v : E) (x : E) : F := fderiv ℂ f x v

theorem hasDerivAt_on_line {f : E → F} {x : E} (hf : DifferentiableAt ℂ f x) (v : E) :
    HasDerivAt (fun t : ℂ => f (x + t • v)) (applyAt f v x) 0 := by
  have hs : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x)
  have hx : x = x + (0 : ℂ) • v := by simp
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hs hx

variable [CompleteSpace F]

theorem analyticAt {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (v : E) :
    AnalyticAt ℂ (applyAt f v) x := by
  let A : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F v
  exact (A.analyticAt (fderiv ℂ f x)).comp (f := fderiv ℂ f) hf.fderiv

private theorem derivative_applyAt {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (v u : E) :
    applyAt (applyAt f v) u x = fderiv ℂ (fderiv ℂ f) x u v := by
  let A : (E →L[ℂ] F) →L[ℂ] F := ContinuousLinearMap.apply ℂ F v
  have hD := A.hasFDerivAt.comp x hf.fderiv.differentiableAt.hasFDerivAt
  exact congrArg (fun L : E →L[ℂ] F => L u) hD.fderiv

/-- Constant coordinate derivatives commute on a holomorphic function. -/
theorem commute {f : E → F} {x : E} (hf : AnalyticAt ℂ f x) (u v : E) :
    applyAt (applyAt f v) u x = applyAt (applyAt f u) v x := by
  have h : ContDiffAt ℂ ω f x := hf.contDiffAt
  exact (derivative_applyAt hf v u).trans
    ((h.isSymmSndFDerivAt_of_omega u v).trans (derivative_applyAt hf u v).symm)

#print axioms hasDerivAt_on_line
#print axioms analyticAt
#print axioms commute

end CodexAIGC.AnalyticDirectionalDerivative
