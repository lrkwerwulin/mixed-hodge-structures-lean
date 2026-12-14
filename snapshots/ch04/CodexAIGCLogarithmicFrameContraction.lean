import CodexAIGCLogarithmicCoordinateConeFormula
import Mathlib.Analysis.Normed.Module.Alternating.Curry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.LogarithmicFrameContraction

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula

variable {d p : ℕ}

/-- Insert the selected logarithmic vector in the first slot. -/
def contraction (K : Finset (Fin d)) (i : Fin d) (a : E d → Form d (p+1)) (z : E d) : Form d p :=
  (a z).curryLeft (frame K i z)

theorem coefficient_contraction (K : Finset (Fin d)) (i : Fin d)
    (a : E d → Form d (p+1)) (L : Fin p → Fin d) (z : E d) :
    coefficient K (contraction K i a) L z = coefficient K a (Fin.cons (α := fun _ => Fin d) i L) z := by
  simp only [coefficient, contraction, ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.cons_zero]
  · simp [Fin.cons_succ]

theorem repeated_coordinate (K : Finset (Fin d)) (i : Fin d)
    (a : E d → Form d (p+1)) (L : Fin p → Fin d) (z : E d) {j : Fin p} (hj : L j = i) :
    coefficient K (contraction K i a) L z = 0 := by
  rw [coefficient_contraction]
  change (a z) (fun k => frame K (Fin.cons (α := fun _ => Fin d) i L k) z) = 0
  apply (a z).map_eq_zero_of_eq _ (i := 0) (j := j.succ)
  · simp only [Fin.cons_zero, Fin.cons_succ, hj]
  · exact Ne.symm (Fin.succ_ne_zero j)

theorem analytic (K : Finset (Fin d)) (i : Fin d) {a : E d → Form d (p+1)} {z : E d}
    (ha : AnalyticAt ℂ a z) : AnalyticAt ℂ (contraction K i a) z := by
  let A : Form d (p+1) →L[ℂ] Form d p :=
    (ContinuousLinearMap.apply ℂ (Form d p) (normal i)).comp
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  have hA : AnalyticAt ℂ (fun w => A (a w)) z := (A.analyticAt (a z)).comp (f := a) ha
  let s (w : E d) := if i ∈ K then w i else 1
  have hs : AnalyticAt ℂ s z := by
    by_cases hi : i ∈ K
    · have he : s = fun w : E d => w i := funext (fun _ => if_pos hi)
      rw [he]
      exact (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt z
    · have he : s = fun _ : E d => 1 := funext (fun _ => if_neg hi)
      rw [he]
      exact analyticAt_const
  have he : contraction K i a = fun w => s w • A (a w) := by
    funext w
    rw [contraction, frame_eq_smul, map_smul]
    rfl
  rw [he]
  exact hs.smul hA

#print axioms coefficient_contraction
#print axioms repeated_coordinate
#print axioms analytic

end CodexAIGC.LogarithmicFrameContraction
