import CodexAIGCLogarithmicCoordinateFrame
import CodexAIGCLogCoordinateBasis
import CodexAIGCCoordinateDeterminantWedge
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace CodexAIGC.LogarithmicFrameSynthesis

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame
  LogCoordinateBasis
open AlternatingCoordinateExpansion (SortedIndex)

variable {d p : ℕ}

private def frameScale (K : Finset (Fin d)) (z : E d) (i : Fin d) : ℂ :=
  if i ∈ K then z i else 1

private theorem determinant_on_frame (K : Finset (Fin d)) (z : E d)
    (J L : SortedIndex d p) :
    CoordinateDeterminantWedge.determinant J.val (fun j => frame K (L.val j) z) =
      (∏ j : Fin p, frameScale K z (L.val j)) * (if J = L then 1 else 0) := by
  classical
  let A : Matrix (Fin p) (Fin p) ℂ := fun i j => normal (L.val j) (J.val i)
  have he : (fun i j => frame K (L.val j) z (J.val i)) =
      Matrix.of (fun i j => frameScale K z (L.val j) * A i j) := by
    funext i j
    simp only [frame_eq_smul]
    rfl
  rw [CoordinateDeterminantWedge.determinant_apply, he, Matrix.det_mul_row]
  exact congrArg (fun t : ℂ => (∏ j : Fin p, frameScale K z (L.val j)) * t)
    (determinant_sorted_basis J L)

private theorem scale_cancel (K : Finset (Fin d)) (z : E d)
    (hz : ∀ i ∈ K, z i ≠ 0) (J : SortedIndex d p) :
    factor K z J * (∏ j : Fin p, frameScale K z (J.val j)) = 1 := by
  unfold factor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  by_cases h : J.val j ∈ K
  · simp only [scale,frameScale,if_pos h,inv_mul_cancel₀ (hz _ h)]
  · simp only [scale,frameScale,if_neg h,mul_one]

/-- Realization of the given coefficients in the logarithmic frame. -/
def form (K : Finset (Fin d)) (g : SortedIndex d p → E d → ℂ) (z : E d) : Form d p :=
  ∑ J : SortedIndex d p, (g J z * factor K z J) • CoordinateDeterminantWedge.determinant J.val

theorem coefficient (K : Finset (Fin d)) (g : SortedIndex d p → E d → ℂ)
    (z : E d) (hz : ∀ i ∈ K, z i ≠ 0) (L : SortedIndex d p) :
    form K g z (fun j => frame K (L.val j) z) = g L z := by
  classical
  simp only [form,ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,determinant_on_frame]
  rw [Finset.sum_eq_single L]
  · simp only [if_true, mul_one, mul_assoc, scale_cancel K z hz]
  · intro J _ hJL
    simp [hJL]
  · simp

private theorem scale_analytic (K : Finset (Fin d)) (i : Fin d) {z : E d}
    (hz : ∀ i ∈ K, z i ≠ 0) : AnalyticAt ℂ (fun w => scale K w i) z := by
  by_cases hi : i ∈ K
  · have he : (fun w : E d => scale K w i) = fun w => (w i)⁻¹ :=
      funext (fun w => if_pos hi)
    rw [he]
    have hp : AnalyticAt ℂ (fun w : E d => w i) z :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt z
    exact hp.inv (hz i hi)
  · have he : (fun w : E d => scale K w i) = fun _ => 1 :=
      funext (fun w => if_neg hi)
    rw [he]
    exact analyticAt_const

theorem analytic (K : Finset (Fin d)) {g : SortedIndex d p → E d → ℂ}
    {z : E d} (hz : ∀ i ∈ K, z i ≠ 0) (hg : ∀ J, AnalyticAt ℂ (g J) z) :
    AnalyticAt ℂ (form K g) z := by
  apply Finset.univ.analyticAt_fun_sum
  intro J _
  have hfactor : AnalyticAt ℂ (fun w => factor K w J) z :=
    Finset.univ.analyticAt_fun_prod (fun j _ => scale_analytic K (J.val j) hz)
  exact ((hg J).mul hfactor).smul analyticAt_const

#print axioms coefficient
#print axioms analytic

end CodexAIGC.LogarithmicFrameSynthesis
