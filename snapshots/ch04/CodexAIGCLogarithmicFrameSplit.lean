import CodexAIGCCoordinateSplitDomain
import CodexAIGCLogarithmicCoordinateFrame

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.LogarithmicFrameSplit

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame RegularEulerPrimitive
  AnalyticDirectionalDerivative PuncturedDiscEulerSplit

variable {d : ℕ} (i : Fin (d+1)) (K : Finset (Fin (d+1)))

/-- The normal frame derivative is the Euler derivative in the split disk. -/
theorem derivative_normal (hi : i ∈ K) {f : E (d+1) → ℂ} {z : E (d+1)}
    (hf : DifferentiableAt ℂ f z) :
    euler (f ∘ (split i).symm) (split i z) = fderiv ℂ f z (frame K i z) := by
  rw [euler, CoordinateSplitDomain.derivative_normal i hf, frame_eq_smul, if_pos hi]
  change z i * fderiv ℂ f z (normal i) = fderiv ℂ f z (z i • normal i)
  rw [map_smul, smul_eq_mul]

/-- A tangential frame derivative is a constant directional derivative
in the parameter space multiplied by a function of the parameter alone. -/
theorem derivative_tangent {f : E (d+1) → ℂ} {z : E (d+1)}
    (hf : DifferentiableAt ℂ f z) (j : Fin d) :
    (if i.succAbove j ∈ K then (split i z).1 j else 1) *
        applyAt (f ∘ (split i).symm) (Pi.single j 1, 0) (split i z) =
      fderiv ℂ f z (frame K (i.succAbove j) z) := by
  rw [CoordinateSplitDomain.derivative_parameter i hf, frame_eq_smul]
  change (if i.succAbove j ∈ K then z (i.succAbove j) else 1) *
      fderiv ℂ f z (normal (i.succAbove j)) =
    fderiv ℂ f z ((if i.succAbove j ∈ K then z (i.succAbove j) else 1) • normal (i.succAbove j))
  rw [map_smul, smul_eq_mul]

#print axioms derivative_normal
#print axioms derivative_tangent

end CodexAIGC.LogarithmicFrameSplit
