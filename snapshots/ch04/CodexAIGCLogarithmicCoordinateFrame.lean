import CodexAIGCCoordinateDivisionCoefficients
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace CodexAIGC.LogarithmicCoordinateFrame

open CoordinateDivisionCoefficients VectorField

variable {d : ℕ}

private def radial (i : Fin d) : E d →L[ℂ] E d :=
  (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).smulRight (normal i)

/-- Use the Euler vector in each normal coordinate and the coordinate
vector in the other coordinates. -/
def frame (K : Finset (Fin d)) (i : Fin d) (z : E d) : E d :=
  if i ∈ K then radial i z else normal i

theorem frame_eq_smul (K : Finset (Fin d)) (i : Fin d) (z : E d) :
    frame K i z = (if i ∈ K then z i else 1) • normal i := by
  by_cases hi : i ∈ K
  · simp [frame,hi,radial]
  · simp [frame,hi]

private theorem frame_pos {K : Finset (Fin d)} {i : Fin d} (h : i ∈ K) :
    frame K i = (radial i : E d → E d) := by
  funext z
  exact if_pos h

private theorem frame_neg {K : Finset (Fin d)} {i : Fin d} (h : i ∉ K) :
    frame K i = fun _ : E d => normal i := by
  funext z
  exact if_neg h

theorem differentiableAt (K : Finset (Fin d)) (i : Fin d) (z : E d) :
    DifferentiableAt ℂ (frame K i) z := by
  by_cases h : i ∈ K
  · rw [frame_pos h]
    exact (radial i).differentiableAt
  · rw [frame_neg h]
    exact differentiableAt_const (c := normal i)

private theorem frame_off (K : Finset (Fin d)) {i j : Fin d} (h : j ≠ i) (z : E d) :
    frame K i z j = 0 := by
  rw [frame_eq_smul]
  simp [normal, Pi.single_eq_of_ne h]

private theorem derivative_off (K : Finset (Fin d)) {i j : Fin d} (h : i ≠ j)
    (z : E d) : fderiv ℂ (frame K j) z (frame K i z) = 0 := by
  by_cases hj : j ∈ K
  · rw [frame_pos hj, (radial j).fderiv]
    simp [radial, frame_off K (Ne.symm h) z]
  · rw [frame_neg hj]
    simp

theorem bracket_zero (K : Finset (Fin d)) (i j : Fin d) (z : E d) :
    lieBracket ℂ (frame K i) (frame K j) z = 0 := by
  by_cases h : i = j
  · subst j
    simp [lieBracket]
  · unfold lieBracket
    rw [derivative_off K h z, derivative_off K (Ne.symm h) z, sub_self]

abbrev Form (d p : ℕ) := E d [⋀^Fin p]→L[ℂ] ℂ

/-- The exterior derivative in the logarithmic coordinate frame is the
alternating sum of coefficient derivatives along the frame vectors. -/
theorem exterior_coefficient (K : Finset (Fin d)) {p : ℕ}
    {ω : E d → Form d p} {z : E d} (hω : DifferentiableAt ℂ ω z)
    (J : Fin (p+1) → Fin d) :
    extDeriv ω z (fun k => frame K (J k) z) =
      ∑ k : Fin (p+1), ((-1 : ℤ)^k.val) •
        fderiv ℂ (fun x => ω x (fun j => frame K (J (k.succAbove j)) x)) z
          (frame K (J k) z) := by
  let V (k : Fin (p+1)) := frame K (J k)
  have hV (k : Fin (p+1)) : DifferentiableAt ℂ (V k) z :=
    differentiableAt K (J k) z
  have hB : Pairwise fun k l => lieBracket ℂ (V k) (V l) z = 0 :=
    fun k l _ => bracket_zero K (J k) (J l) z
  exact extDeriv_apply_vectorField_of_pairwise_commute hω hV hB

#print axioms bracket_zero
#print axioms exterior_coefficient

end CodexAIGC.LogarithmicCoordinateFrame
