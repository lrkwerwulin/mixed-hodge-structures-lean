import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.ExteriorDerivativeRestrictScalars
open ContinuousAlternatingMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem derivative {p : ℕ} (a : E → E [⋀^Fin p]→L[ℂ] ℂ) (x : E)
    (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun z => (a z).restrictScalars ℝ) x = (extDeriv a x).restrictScalars ℝ := by
  let R : (E [⋀^Fin p]→L[ℂ] ℂ) →L[ℝ] (E [⋀^Fin p]→L[ℝ] ℂ) :=
    (ContinuousAlternatingMap.restrictScalarsLI ℝ).toContinuousLinearMap
  have hR : DifferentiableAt ℝ (fun z => (a z).restrictScalars ℝ) x :=
    R.differentiableAt.comp x (ha.restrictScalars ℝ)
  ext v
  change extDeriv (fun z => (a z).restrictScalars ℝ) x v = extDeriv a x v
  rw [extDeriv_apply hR,extDeriv_apply ha]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (ha.continuousAlternatingMap_apply_const (i.removeNth v)).fderiv_restrictScalars
    (𝕜 := ℝ)
  change (-1 : ℤ)^i.val • fderiv ℝ (fun z => a z (i.removeNth v)) x (v i) = _
  rw [h]
  rfl

end CodexAIGC.ExteriorDerivativeRestrictScalars
