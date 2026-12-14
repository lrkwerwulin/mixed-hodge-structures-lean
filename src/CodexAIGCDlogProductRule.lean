import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.Basic

noncomputable section
set_option autoImplicit false
namespace CodexAIGC.DlogProductRule
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def value (q : E → ℂ) (z : E) : E [⋀^Fin 1]→L[ℂ] ℂ :=
  (q z)⁻¹ • ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1) (fderiv ℂ q z)

theorem apply_value (q : E → ℂ) (z : E) (v : Fin 1 → E) :
    value q z v = (q z)⁻¹ * fderiv ℂ q z (v 0) := rfl

theorem mul (u v : E → ℂ) (z : E) (hu : DifferentiableAt ℂ u z)
    (hv : DifferentiableAt ℂ v z) (hun : u z ≠ 0) (hvn : v z ≠ 0) :
    value (fun w => u w * v w) z = value u z + value v z := by
  ext t
  simp only [ContinuousAlternatingMap.add_apply,apply_value,fderiv_fun_mul hu hv,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem congr {u v : E → ℂ} {z : E} (h : u =ᶠ[nhds z] v) : value u z = value v z := by
  rw [value,value,h.eq_of_nhds,h.fderiv_eq]

end CodexAIGC.DlogProductRule
