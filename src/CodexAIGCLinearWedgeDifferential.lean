import CodexAIGCRightWedgeAlternatize
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.LinearWedgeDifferential
open ContinuousAlternatingMap ComplexAlternatingWedge RightWedgeAlternatize
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

def left (p : ℕ) (l : E →L[ℂ] ℂ) : Alt p E →L[ℂ] Alt (p+1) E :=
  (alternatizeUncurryFinCLM ℂ E ℂ).comp (ContinuousLinearMap.smulRightL ℂ E (Alt p E) l)

theorem left_apply (p : ℕ) (l : E →L[ℂ] ℂ) (a : Alt p E) :
    left p l a = alternatizeUncurryFin (l.smulRight a) := rfl

theorem anticommute {p : ℕ} (l : E →L[ℂ] ℂ) (A : E →L[ℂ] Alt p E) :
    alternatizeUncurryFin ((left p l).comp A) + left (p+1) l (alternatizeUncurryFin A) = 0 := by
  let T := ContinuousLinearMap.smulRightL ℂ E (Alt p E) l
  let F := T.comp A
  let G := l.smulRight A
  have hsecond : left (p+1) l (alternatizeUncurryFin A) =
      alternatizeUncurryFin ((alternatizeUncurryFinCLM ℂ E ℂ).comp G) := by
    change alternatizeUncurryFin (l.smulRight (alternatizeUncurryFin A)) = _
    apply congrArg alternatizeUncurryFin
    apply ContinuousLinearMap.ext
    intro v
    change l v • alternatizeUncurryFin A = alternatizeUncurryFin (l v • A)
    exact (alternatizeUncurryFin_smul _ _).symm
  calc
    _ = alternatizeUncurryFin ((alternatizeUncurryFinCLM ℂ E ℂ).comp F) +
        alternatizeUncurryFin ((alternatizeUncurryFinCLM ℂ E ℂ).comp G) := by rw [hsecond]; rfl
    _ = alternatizeUncurryFin ((alternatizeUncurryFinCLM ℂ E ℂ).comp (F+G)) := by
      rw [ContinuousLinearMap.comp_add,alternatizeUncurryFin_add]
    _ = 0 := by
      apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      intro v w
      ext u
      change l w * A v u + l v * A w u = l v * A w u + l w * A v u
      ring

theorem derivative_left {p : ℕ} (l : E →L[ℂ] ℂ) (a : E → Alt p E)
    (x : E) (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => left p l (a y)) x + left (p+1) l (extDeriv a x) = 0 := by
  have hd : fderiv ℂ (fun y => left p l (a y)) x = (left p l).comp (fderiv ℂ a x) :=
    ((left p l).hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [extDeriv,hd,extDeriv]
  exact anticommute l (fderiv ℂ a x)

theorem right_constant {p : ℕ} (l : E →L[ℂ] ℂ) (a : E → Alt p E)
    (x : E) (ha : DifferentiableAt ℂ a x) :
    extDeriv (fun y => wedge (a y) (one l)) x = wedge (extDeriv a x) (one l) := by
  have he : (fun y => wedge (a y) (one l)) = (fun y => (-1 : ℂ)^p • left p l (a y)) :=
    funext (fun y => wedge_eq (a y) l)
  rw [he]
  change extDeriv ((-1 : ℂ)^p • (fun y => left p l (a y))) x = _
  rw [extDeriv_smul,wedge_eq]
  change (-1 : ℂ)^p • extDeriv (fun y => left p l (a y)) x =
    (-1 : ℂ)^(p+1) • left (p+1) l (extDeriv a x)
  have hd := add_eq_zero_iff_eq_neg.mp (derivative_left l a x ha)
  rw [hd,pow_succ,mul_smul]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.neg_apply,smul_eq_mul]
  ring

theorem left_square {p : ℕ} (l : E →L[ℂ] ℂ) (a : Alt p E) :
    left (p+1) l (left p l a) = 0 := by
  let F := l.smulRight (l.smulRight a)
  have he : l.smulRight (left p l a) = (alternatizeUncurryFinCLM ℂ E ℂ).comp F := by
    apply ContinuousLinearMap.ext
    intro v
    change l v • alternatizeUncurryFin (l.smulRight a) =
      alternatizeUncurryFin (l v • l.smulRight a)
    exact (alternatizeUncurryFin_smul _ _).symm
  rw [left_apply,he]
  apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
  intro v w
  ext u
  change l v * (l w * a u) = l w * (l v * a u)
  ring

theorem left_right_zero {p : ℕ} (l : E →L[ℂ] ℂ) (a : Alt p E) :
    left (p+1) l (wedge a (one l)) = 0 := by
  rw [wedge_eq,map_smul]
  change (-1 : ℂ)^p • left (p+1) l (left p l a) = 0
  rw [left_square]
  ext v
  change (-1 : ℂ)^p * (0 : ℂ) = 0
  exact mul_zero _

end CodexAIGC.LinearWedgeDifferential
