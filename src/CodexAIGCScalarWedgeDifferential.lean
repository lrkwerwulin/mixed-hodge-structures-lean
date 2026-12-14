import CodexAIGCLinearWedgeDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.ScalarWedgeDifferential
open ContinuousAlternatingMap ComplexAlternatingWedge RightWedgeAlternatize LinearWedgeDifferential
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem product {p : ℕ} (f : E → ℂ) (a : E → Alt p E) (x : E)
    (hf : DifferentiableAt ℂ f x) (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => f y • a y) x =
      alternatizeUncurryFin ((fderiv ℂ f x).smulRight (a x)) + f x • extDeriv a x := by
  have hd : fderiv ℂ (fun y => f y • a y) x =
      (fderiv ℂ f x).smulRight (a x) + f x • fderiv ℂ a x := by
    simpa only [Pi.smul_apply,add_comm] using! (hf.hasFDerivAt.smul ha.hasFDerivAt).fderiv
  rw [extDeriv,hd]
  simp only [alternatizeUncurryFin_add,alternatizeUncurryFin_smul]
  rfl

theorem right_scalar {p : ℕ} (l : E →L[ℂ] ℂ) (g : E → ℂ) (a : E → Alt p E)
    (x : E) (c : ℂ) (ha : DifferentiableAt ℂ a x) (hg : DifferentiableAt ℂ g x)
    (hdg : fderiv ℂ g x = c • l) :
    extDeriv (fun y => wedge (a y) (g y • one l)) x =
      wedge (extDeriv a x) (g x • one l) := by
  have he : (fun y => wedge (a y) (g y • one l)) =
      (fun y => g y • wedge (a y) (one l)) := funext (fun y => wedge_smul_right _ _ _)
  have hA : DifferentiableAt ℂ (fun y => wedge (a y) (one l)) x := by
    have h : DifferentiableAt ℂ (fun y => (-1 : ℂ)^p • left p l (a y)) x := by
      simpa only [Pi.smul_apply,Function.comp_apply] using!
        ((left p l).differentiableAt.comp x ha).const_smul ((-1 : ℂ)^p)
    convert h using 1
    funext y
    exact wedge_eq (a y) l
  have hc : (c • l).smulRight (wedge (a x) (one l)) =
      c • l.smulRight (wedge (a x) (one l)) := by
    ext v u
    change (c * l v) * wedge (a x) (one l) u = c * (l v * wedge (a x) (one l) u)
    ring
  have hz : alternatizeUncurryFin ((fderiv ℂ g x).smulRight (wedge (a x) (one l))) = 0 := by
    rw [hdg,hc,alternatizeUncurryFin_smul]
    change c • left (p+1) l (wedge (a x) (one l)) = 0
    rw [left_right_zero]
    ext v
    change c * (0 : ℂ) = 0
    exact mul_zero _
  rw [he,product g _ x hg hA,hz,zero_add,right_constant l a x ha,wedge_smul_right]

theorem right_inverse {p : ℕ} (l : E →L[ℂ] ℂ) (a : E → Alt p E)
    (x : E) (ha : DifferentiableAt ℂ a x) (hl : l x ≠ 0) :
    extDeriv (fun y => wedge (a y) ((l y)⁻¹ • one l)) x =
      wedge (extDeriv a x) ((l x)⁻¹ • one l) := by
  have hi : HasFDerivAt (fun y : E => (l y)⁻¹)
      ((-(l x ^ 2)⁻¹) • l) x := by
    have h : HasFDerivAt (fun y : E => (l y)⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(l x ^ 2)⁻¹)).comp l) x :=
      (hasFDerivAt_inv hl).comp x l.hasFDerivAt
    have heq : ((ContinuousLinearMap.toSpanSingleton ℂ (-(l x ^ 2)⁻¹)).comp l) =
        (-(l x ^ 2)⁻¹) • l := by
      apply ContinuousLinearMap.ext
      intro v
      change l v * (-(l x ^ 2)⁻¹) = -(l x ^ 2)⁻¹ * l v
      ring
    rw [heq] at h
    exact h
  exact right_scalar l (fun y => (l y)⁻¹) a x (-(l x ^ 2)⁻¹) ha hi.differentiableAt hi.fderiv

end CodexAIGC.ScalarWedgeDifferential
