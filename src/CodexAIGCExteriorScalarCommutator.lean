import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open ContinuousAlternatingMap
namespace CodexAIGC.ExteriorScalarCommutator
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {f g : E → ℂ} {a : E → E [⋀^Fin n]→L[ℂ] ℂ} {x : E}

theorem product (hf : DifferentiableAt ℂ f x) (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => f y • a y) x =
      alternatizeUncurryFin ((fderiv ℂ f x).smulRight (a x)) + f x • extDeriv a x := by
  have hd : fderiv ℂ (fun y => f y • a y) x =
      (fderiv ℂ f x).smulRight (a x) + f x • fderiv ℂ a x := by
    simpa only [Pi.smul_apply,add_comm] using! (hf.hasFDerivAt.smul ha.hasFDerivAt).fderiv
  rw [extDeriv,hd]
  simp only [alternatizeUncurryFin_add,alternatizeUncurryFin_smul]
  rfl

theorem commutator (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (ha : DifferentiableAt ℂ a x) :
    g x • extDeriv (fun y => f y • a y) x =
      extDeriv (fun y => f y • (g y • a y)) x -
        f x • extDeriv (fun y => g y • a y) x + f x • (g x • extDeriv a x) := by
  have hp : extDeriv (fun y => f y • (g y • a y)) x =
      alternatizeUncurryFin ((fderiv ℂ f x).smulRight (g x • a x)) +
        f x • extDeriv (fun y => g y • a y) x := by
    simpa only [Pi.smul_apply] using! product hf (hg.smul ha)
  rw [product hf ha,hp]
  have h : (fderiv ℂ f x).smulRight (g x • a x) =
      g x • (fderiv ℂ f x).smulRight (a x) := by
    ext v w
    simp [smul_smul,mul_comm]
  rw [h,alternatizeUncurryFin_smul]
  module

theorem linearity (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x)
    (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => f y • (g y • a y)) x -
        f x • extDeriv (fun y => g y • a y) x =
      g x • (extDeriv (fun y => f y • a y) x - f x • extDeriv a x) := by
  have h := commutator hf hg ha
  rw [smul_sub]
  rw [h]
  module

end CodexAIGC.ExteriorScalarCommutator
