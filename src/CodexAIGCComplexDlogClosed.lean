import CodexAIGCScalarWedgeDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.ComplexDlogClosed
open ContinuousAlternatingMap ComplexAlternatingWedge RightWedgeAlternatize
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem rank_one (l : E →L[ℂ] ℂ) (c : ℂ) :
    alternatizeUncurryFin ((c • l).smulRight (one l)) = 0 := by
  ext v
  rw [alternatizeUncurryFin_apply]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,
    one_smul,neg_smul,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,ContinuousAlternatingMap.coe_zero,Pi.zero_apply]
  change c * l (v 0) * l (v 1) + -(c * l (v 1) * l (v 0)) = 0
  ring

theorem inverse_derivative (l : E →L[ℂ] ℂ) (x : E) (hx : l x ≠ 0) :
    HasFDerivAt (fun y : E => (l y)⁻¹) ((-(l x ^ 2)⁻¹) • l) x := by
  have h := (hasFDerivAt_inv hx).comp x l.hasFDerivAt
  convert h using 1 <;> first
  | rfl
  | apply ContinuousLinearMap.ext
    intro v
    change (-(l x ^ 2)⁻¹) * l v = l v * (-(l x ^ 2)⁻¹)
    ring

theorem inverse_one [FiniteDimensional ℂ E] (l : E →L[ℂ] ℂ) (x : E) (hx : l x ≠ 0) :
    extDeriv (fun y => (l y)⁻¹ • one l) x = 0 := by
  have hi := inverse_derivative l x hx
  have hd : extDeriv (fun _ : E => one l) x = 0 := by
    have hc : fderiv ℂ (fun _ : E => one l) x = 0 :=
      (hasFDerivAt_const (𝕜 := ℂ) (one l) x).fderiv
    rw [extDeriv,hc]
    exact (alternatizeUncurryFinCLM ℂ E ℂ).map_zero
  rw [ScalarWedgeDifferential.product (fun y => (l y)⁻¹) (fun _ => one l) x
    hi.differentiableAt (differentiableAt_const (one l)),hd,smul_zero,add_zero,hi.fderiv,rank_one]

end CodexAIGC.ComplexDlogClosed
