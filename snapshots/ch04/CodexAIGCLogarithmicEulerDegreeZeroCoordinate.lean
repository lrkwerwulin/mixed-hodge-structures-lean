import CodexAIGCLogarithmicFrameSplit
import Mathlib.Analysis.Analytic.Linear

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicEulerDegreeZeroCoordinate

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame LogarithmicFrameSplit
  RegularEulerPrimitive PuncturedDiscEulerSplit

variable {d : ℕ}

/-- Scalar evaluation of a genuine degree-zero alternating form. -/
def scalar (a : E d → Form d 0) (z : E d) : ℂ := a z Fin.elim0

theorem scalar_analytic {a : E d → Form d 0} {z : E d}
    (ha : AnalyticAt ℂ a z) : AnalyticAt ℂ (scalar a) z := by
  let L : Form d 0 →L[ℂ] ℂ := ContinuousAlternatingMap.apply ℂ (E d) ℂ Fin.elim0
  exact (L.analyticAt (a z)).comp (f := a) ha

/-- The zero-form associated with a scalar holomorphic function uses
mathlib's isometric equivalence in degree zero. -/
def form (f : E d → ℂ) (z : E d) : Form d 0 :=
  ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (E d) ℂ (Fin 0) (f z)

theorem form_analytic {f : E d → ℂ} {z : E d} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (form f) z := by
  let L := ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (E d) ℂ (Fin 0)
  exact (L.toContinuousLinearMap.analyticAt (f z)).comp (f := f) hf

theorem form_scalar (a : E d → Form d 0) (z : E d) : form (scalar a) z = a z := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = (Fin.elim0 : Fin 0 → E d) := Subsingleton.elim _ _
  subst v
  rfl

private theorem exterior_value {a : E d → Form d 0} {z : E d}
    (ha : AnalyticAt ℂ a z) (w : E d) :
    extDeriv a z (fun _ : Fin 1 => w) = fderiv ℂ (scalar a) z w := by
  let v : Fin 1 → E d := fun _ => w
  change extDeriv a z v = fderiv ℂ (scalar a) z (v 0)
  rw [extDeriv_apply ha.differentiableAt, Fin.sum_univ_one]
  have he : (0 : Fin 1).removeNth v = (Fin.elim0 : Fin 0 → E d) := Subsingleton.elim _ _
  simp only [he, Fin.val_zero, pow_zero, one_smul]
  rfl

/-- The normal coefficient of the derivative is the coordinate Euler derivative. -/
theorem exterior_frame (K : Finset (Fin d)) (i : Fin d) (hi : i ∈ K)
    {a : E d → Form d 0} {z : E d} (ha : AnalyticAt ℂ a z) :
    extDeriv a z (fun _ : Fin 1 => frame K i z) =
      z i * fderiv ℂ (scalar a) z (normal i) := by
  rw [exterior_value ha, frame_eq_smul, if_pos hi, map_smul, smul_eq_mul]

/-- The same coefficient under the split chart is the vertical Euler derivative. -/
theorem exterior_normal (i : Fin (d+1)) (K : Finset (Fin (d+1))) (hi : i ∈ K)
    {a : E (d+1) → Form (d+1) 0} {z : E (d+1)} (ha : AnalyticAt ℂ a z) :
    extDeriv a z (fun _ : Fin 1 => frame K i z) =
      euler (scalar a ∘ (split i).symm) (split i z) := by
  rw [LogarithmicFrameSplit.derivative_normal i K hi (scalar_analytic ha).differentiableAt]
  exact exterior_value ha (frame K i z)

#print axioms form_analytic
#print axioms form_scalar
#print axioms exterior_frame
#print axioms exterior_normal

end CodexAIGC.LogarithmicEulerDegreeZeroCoordinate
