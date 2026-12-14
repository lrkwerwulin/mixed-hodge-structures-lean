import CodexAIGCLogarithmicFactorDerivative
import CodexAIGCCoordinateDeterminantWedge

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicZeroNormalDeterminant

open AlternatingCoordinateExpansion LogarithmicFactorDerivative ComplexAlternatingWedge

variable {d : ℕ}

def scalar (a : Form d 0) : ℂ := a (fun i => Fin.elim0 i)

private theorem cast_wedge {p q : ℕ} (h : p = q) (a : Form d p) (b : Form d 1) :
    cast (congrArg (Form d) (congrArg Nat.succ h)) (wedge a b) =
      wedge (cast (congrArg (Form d) h) a) b := by
  subst q
  rfl

/-- Appending a specified list of logarithmic coordinates to an actual
zero-form gives that zero-form's scalar times the same ordered determinant.
No sorting or total-branch-count condition is involved. -/
theorem append_eq (a : Form d 0) (z : E d) :
    ∀ (m : ℕ) (N : Fin m → Fin d),
      cast (congrArg (Form d) (Nat.zero_add m)) (append (fun _ => a) m N z) =
        scalar a • CoordinateDeterminantWedge.weighted (fun j => (z j)⁻¹) N := by
  intro m
  induction m with
  | zero =>
    intro N
    apply ContinuousAlternatingMap.ext
    intro v
    change a v = (scalar a • CoordinateDeterminantWedge.weighted (fun j => (z j)⁻¹) N) v
    rw [ContinuousAlternatingMap.smul_apply, CoordinateDeterminantWedge.weighted_apply,
      Matrix.det_fin_zero, smul_eq_mul, mul_one]
    exact congrArg a (Subsingleton.elim _ _)
  | succ m ih =>
    intro N
    change cast (congrArg (Form d) (congrArg Nat.succ (Nat.zero_add m)))
      (wedge (append (fun _ => a) m (Fin.init N) z) (covector (N (Fin.last m)) z)) = _
    rw [cast_wedge (Nat.zero_add m), ih, wedge_smul_left]
    congr 1
    simpa only [covector, Fin.snoc_init_self] using
      CoordinateDeterminantWedge.weighted_snoc (fun j => (z j)⁻¹)
        (Fin.init N) (N (Fin.last m))

end CodexAIGC.LogarithmicZeroNormalDeterminant

#print axioms CodexAIGC.LogarithmicZeroNormalDeterminant.append_eq
