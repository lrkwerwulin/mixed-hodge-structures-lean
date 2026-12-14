import CodexAIGCRealLinearWedgeDifferential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.RealClosedWedgeDifferential
open ContinuousAlternatingMap RealRightWedgeAlternatize RealLinearWedgeDifferential
open RealAlternatingRightSwap (wedge wedge_apply)
open FiniteAlternatingWedge (Alt)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance altComplexNormed (p : ℕ) : NormedSpace ℂ (Alt p E) :=
  inferInstanceAs (NormedSpace ℂ (E [⋀^Fin p]→L[ℝ] ℂ))

local instance innerGroup (p : ℕ) : AddCommGroup (E →L[ℝ] Alt p E) := inferInstance

local instance innerTopologicalGroup (p : ℕ) :
    IsTopologicalAddGroup (E →L[ℝ] Alt p E) := inferInstance

local instance innerContinuousAdd (p : ℕ) : ContinuousAdd (E →L[ℝ] Alt p E) :=
  (inferInstance : IsTopologicalAddGroup (E →L[ℝ] Alt p E)).toContinuousAdd

def smulLeftR (p : ℕ) (a : Alt p E) : (E →L[ℝ] ℂ) →L[ℝ] E →L[ℝ] Alt p E where
  toFun l := l.smulRight a
  map_add' l k := by
    apply ContinuousLinearMap.ext
    intro v
    exact add_smul (l v) (k v) a
  map_smul' r l := by
    apply ContinuousLinearMap.ext
    intro v
    exact smul_assoc r (l v) a
  cont := by
    apply (continuous_clm_apply (𝕜 := ℝ) (E := E) (F := Alt p E)).2
    intro v
    change Continuous (fun l : E →L[ℝ] ℂ => l v • a)
    exact (ContinuousLinearMap.apply ℝ ℂ v).continuous.smul continuous_const

def smulBilinear (p : ℕ) :
    (E →L[ℝ] ℂ) →L[ℝ] Alt p E →L[ℝ] E →L[ℝ] Alt p E where
  toFun l := smulRightR p l
  map_add' l k := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro v
    exact add_smul (l v) (k v) a
  map_smul' r l := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro v
    exact smul_assoc r (l v) a
  cont := by
    apply (continuous_clm_apply (𝕜 := ℝ) (E := Alt p E)
      (F := E →L[ℝ] Alt p E)).2
    intro a
    exact (smulLeftR p a).continuous

theorem hasFDerivAt_smulRight {p : ℕ} (l : E → E →L[ℝ] ℂ) (a : E → Alt p E)
    (x : E) (hl : DifferentiableAt ℝ l x) (ha : DifferentiableAt ℝ a x) :
    HasFDerivAt (fun y => (l y).smulRight (a y))
      ((smulRightR p (l x)).comp (fderiv ℝ a x) +
        (smulLeftR p (a x)).comp (fderiv ℝ l x)) x := by
  convert ContinuousLinearMap.hasFDerivAt_of_bilinear (𝕜 := ℝ)
    (E := E →L[ℝ] ℂ) (F := Alt p E) (G := E →L[ℝ] Alt p E)
    (smulBilinear (E := E) p) hl.hasFDerivAt ha.hasFDerivAt using 1 <;> rfl

theorem derivative_left_variable {p : ℕ} (l : E → E →L[ℝ] ℂ) (a : E → Alt p E)
    (x : E) (hl : DifferentiableAt ℝ l x) (ha : DifferentiableAt ℝ a x)
    (hclosed : ∀ v w, fderiv ℝ l x v w = fderiv ℝ l x w v) :
    extDeriv (fun y => left p (l y) (a y)) x +
      left (p+1) (l x) (extDeriv a x) = 0 := by
  let dl := fderiv ℝ l x
  let da := fderiv ℝ a x
  let F : E →L[ℝ] E →L[ℝ] Alt p E := (smulLeftR p (a x)).comp dl
  let G : E →L[ℝ] E →L[ℝ] Alt p E := (smulRightR p (l x)).comp da
  have hH : HasFDerivAt (fun y => (l y).smulRight (a y)) (G+F) x :=
    hasFDerivAt_smulRight l a x hl ha
  have hd : fderiv ℝ (fun y => left p (l y) (a y)) x =
      (alternatizeUncurryFinCLM ℝ E ℂ).comp (G+F) := by
    have hcomp : HasFDerivAt (fun y => left p (l y) (a y))
        ((alternatizeUncurryFinCLM ℝ E ℂ).comp (G+F)) x := by
      refine HasFDerivAt.comp (𝕜 := ℝ) (F := E →L[ℝ] Alt p E)
        (G := Alt (p+1) E) (f := fun y => (l y).smulRight (a y))
        (g := alternatizeUncurryFinCLM ℝ E ℂ) x ?_ ?_
      · convert (alternatizeUncurryFinCLM ℝ E ℂ).hasFDerivAt using 1
      · convert hH using 1
    exact hcomp.fderiv
  have hF : alternatizeUncurryFin ((alternatizeUncurryFinCLM ℝ E ℂ).comp F) = 0 := by
    apply alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
    intro v w
    change dl v w • a x = dl w v • a x
    rw [hclosed]
  rw [extDeriv,hd,ContinuousLinearMap.comp_add,alternatizeUncurryFin_add,hF,add_zero]
  exact anticommute (l x) da

theorem right_closed {p : ℕ} (l : E → E →L[ℝ] ℂ) (a : E → Alt p E)
    (x : E) (hl : DifferentiableAt ℝ l x) (ha : DifferentiableAt ℝ a x)
    (hclosed : ∀ v w, fderiv ℝ l x v w = fderiv ℝ l x w v) :
    extDeriv (fun y => wedge (a y) (one (l y))) x =
      wedge (extDeriv a x) (one (l x)) := by
  have hL : DifferentiableAt ℝ (fun y => left p (l y) (a y)) x :=
    (alternatizeUncurryFinCLM ℝ E ℂ).differentiableAt.comp x
      (hasFDerivAt_smulRight l a x hl ha).differentiableAt
  have he : (fun y => wedge (a y) (one (l y))) =
      (fun y => (-1 : ℂ)^p • left p (l y) (a y)) :=
    funext (fun y => wedge_eq (a y) (l y))
  rw [he,const_smul _ _ x hL,wedge_eq]
  have hd := add_eq_zero_iff_eq_neg.mp (derivative_left_variable l a x hl ha hclosed)
  rw [hd,pow_succ,mul_smul]
  ext v
  simp only [left_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply,smul_eq_mul]
  ring

def functional : Alt 1 E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
theorem one_functional (b : Alt 1 E) : one (functional b) = b :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).apply_symm_apply b

omit [FiniteDimensional ℝ E] in
theorem closed_symmetry (b : E → Alt 1 E) (x : E)
    (hb : DifferentiableAt ℝ b x) (hz : extDeriv b x = 0) :
    ∀ v w, fderiv ℝ (fun y => functional (b y)) x v w =
      fderiv ℝ (fun y => functional (b y)) x w v := by
  have hd : fderiv ℝ (fun y => functional (b y)) x =
      (functional (E := E)).comp (fderiv ℝ b x) :=
    ((functional (E := E)).hasFDerivAt.comp x hb.hasFDerivAt).fderiv
  intro v w
  have he : fderiv ℝ b x v (fun _ => w) - fderiv ℝ b x w (fun _ => v) = 0 := by
    have hc := congrArg (fun t : Alt 2 E => t ![v,w]) hz
    change alternatizeUncurryFin (fderiv ℝ b x) ![v,w] = 0 at hc
    rw [alternatizeUncurryFin_apply] at hc
    have h0 : (0 : Fin 2).removeNth ![v,w] = (fun _ : Fin 1 => w) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have h1 : (1 : Fin 2).removeNth ![v,w] = (fun _ : Fin 1 => v) := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    simpa [Fin.sum_univ_two,h0,h1,sub_eq_add_neg] using hc
  rw [hd]
  change functional (fderiv ℝ b x v) w = functional (fderiv ℝ b x w) v
  change fderiv ℝ b x v (fun _ => w) = fderiv ℝ b x w (fun _ => v)
  exact sub_eq_zero.mp he

theorem right_closed_form {p : ℕ} (b : E → Alt 1 E) (a : E → Alt p E)
    (x : E) (hb : DifferentiableAt ℝ b x) (ha : DifferentiableAt ℝ a x)
    (hz : extDeriv b x = 0) :
    extDeriv (fun y => wedge (a y) (b y)) x = wedge (extDeriv a x) (b x) := by
  let l : E → E →L[ℝ] ℂ := fun y => functional (b y)
  have hl : DifferentiableAt ℝ l x :=
    (functional (E := E)).differentiableAt.comp x hb
  have he : (fun y => wedge (a y) (b y)) =
      (fun y => wedge (a y) (one (l y))) := by
    funext y
    rw [one_functional]
  rw [he,← one_functional (b x)]
  exact right_closed l a x hl ha (closed_symmetry b x hb hz)

end CodexAIGC.RealClosedWedgeDifferential
