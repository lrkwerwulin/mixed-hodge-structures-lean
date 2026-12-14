import CodexAIGCRealRightWedgeAlternatize
import CodexAIGCFiniteAlternatingWedge
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.RealLinearWedgeDifferential
open ContinuousAlternatingMap RealRightWedgeAlternatize
open RealAlternatingRightSwap (wedge wedge_apply)
open FiniteAlternatingWedge (Alt)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance altComplexNormed (p : ℕ) : NormedSpace ℂ (Alt p E) :=
  inferInstanceAs (NormedSpace ℂ (E [⋀^Fin p]→L[ℝ] ℂ))

local instance innerContinuousAdd (p : ℕ) : ContinuousAdd (E →L[ℝ] Alt p E) :=
  (inferInstance : IsTopologicalAddGroup (E →L[ℝ] Alt p E)).toContinuousAdd

def smulRightR (p : ℕ) (l : E →L[ℝ] ℂ) : Alt p E →L[ℝ] E →L[ℝ] Alt p E where
  toFun a := l.smulRight a
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    exact smul_add (l v) a b
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro v
    exact smul_comm (l v) r a
  cont := by
    apply (continuous_clm_apply (𝕜 := ℝ) (E := E) (F := Alt p E)).2
    intro v
    change Continuous (fun a : Alt p E => l v • a)
    exact continuous_id.const_smul (l v)

def left (p : ℕ) (l : E →L[ℝ] ℂ) : Alt p E →L[ℂ] Alt (p+1) E where
  toFun a := alternatizeUncurryFin (l.smulRight a)
  map_add' a b := by
    have he : l.smulRight (a+b) = l.smulRight a + l.smulRight b :=
      (l.smulRightₗ (T := ℂ)).map_add a b
    rw [he,alternatizeUncurryFin_add]
  map_smul' c a := by
    have he : l.smulRight (c • a) = c • l.smulRight a :=
      (l.smulRightₗ (T := ℂ)).map_smul c a
    rw [he,alternatizeUncurryFin_smul]
    rfl
  cont := (alternatizeUncurryFinCLM ℝ E ℂ).continuous.comp (smulRightR p l).continuous

theorem left_apply (p : ℕ) (l : E →L[ℝ] ℂ) (a : Alt p E) :
    left p l a = alternatizeUncurryFin (l.smulRight a) := rfl

theorem anticommute {p : ℕ} (l : E →L[ℝ] ℂ) (A : E →L[ℝ] Alt p E) :
    alternatizeUncurryFin (((left p l).restrictScalars ℝ).comp A) +
      left (p+1) l (alternatizeUncurryFin A) = 0 := by
  let T : Alt p E →L[ℝ] E →L[ℝ] Alt p E := smulRightR p l
  let F : E →L[ℝ] E →L[ℝ] Alt p E := T.comp A
  let G : E →L[ℝ] E →L[ℝ] Alt p E := F.flip
  let H : E →L[ℝ] E →L[ℝ] Alt p E := F+G
  have hsecond : left (p+1) l (alternatizeUncurryFin A) =
      alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℂ).comp G) := by
    rw [left_apply]
    apply congrArg alternatizeUncurryFin
    apply ContinuousLinearMap.ext
    intro v
    change l v • alternatizeUncurryFin A = alternatizeUncurryFin (l v • A)
    exact (alternatizeUncurryFin_smul _ _).symm
  calc
    _ = alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℂ).comp F) +
        alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℂ).comp G) := by rw [hsecond]; rfl
    _ = alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℂ).comp H) := by
      dsimp only [H]
      rw [ContinuousLinearMap.comp_add,alternatizeUncurryFin_add]
    _ = 0 := by
      apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      intro v w
      ext u
      change l w * A v u + l v * A w u = l v * A w u + l w * A v u
      ring

theorem derivative_left {p : ℕ} (l : E →L[ℝ] ℂ) (a : E → Alt p E)
    (x : E) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y => left p l (a y)) x + left (p+1) l (extDeriv a x) = 0 := by
  have hd : fderiv ℝ (fun y => left p l (a y)) x =
      ((left p l).restrictScalars ℝ).comp (fderiv ℝ a x) :=
    (((left p l).restrictScalars ℝ).hasFDerivAt.comp x ha.hasFDerivAt).fderiv
  rw [extDeriv,hd,extDeriv]
  exact anticommute l (fderiv ℝ a x)

omit [FiniteDimensional ℝ E] in
theorem const_smul {p : ℕ} (c : ℂ) (a : E → Alt p E) (x : E)
    (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y => c • a y) x = c • extDeriv a x := by
  have hd : fderiv ℝ (fun y => c • a y) x = c • fderiv ℝ a x :=
    (ha.hasFDerivAt.const_smul c).fderiv
  rw [extDeriv,hd,alternatizeUncurryFin_smul]
  rfl

theorem right_constant {p : ℕ} (l : E →L[ℝ] ℂ) (a : E → Alt p E)
    (x : E) (ha : DifferentiableAt ℝ a x) :
    extDeriv (fun y => wedge (a y) (one l)) x = wedge (extDeriv a x) (one l) := by
  have hL : DifferentiableAt ℝ (fun y => left p l (a y)) x :=
    ((left p l).restrictScalars ℝ).differentiableAt.comp x ha
  have he : (fun y => wedge (a y) (one l)) =
      (fun y => (-1 : ℂ)^p • left p l (a y)) := funext (fun y => wedge_eq (a y) l)
  rw [he,const_smul _ _ x hL,wedge_eq]
  have hd := add_eq_zero_iff_eq_neg.mp (derivative_left l a x ha)
  rw [hd,pow_succ,mul_smul]
  ext v
  simp only [left_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.neg_apply,smul_eq_mul]
  ring

theorem left_square {p : ℕ} (l : E →L[ℝ] ℂ) (a : Alt p E) :
    left (p+1) l (left p l a) = 0 := by
  let F := ((smulRightR p l).comp (l.smulRight a)).flip
  have he : l.smulRight (left p l a) = (alternatizeUncurryFinCLM ℝ E ℂ).comp F := by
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

theorem left_right_zero {p : ℕ} (l : E →L[ℝ] ℂ) (a : Alt p E) :
    left (p+1) l (wedge a (one l)) = 0 := by
  rw [wedge_eq,map_smul]
  change (-1 : ℂ)^p • left (p+1) l (left p l a) = 0
  rw [left_square]
  ext v
  change (-1 : ℂ)^p * (0 : ℂ) = 0
  exact mul_zero _

end CodexAIGC.RealLinearWedgeDifferential
