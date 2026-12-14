import CodexAIGCPuncturedPolydiskExponential
import CodexAIGCSmoothCoordinateFormPullback
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.PuncturedPolydiskCoverDerivative

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskExponential PuncturedPolydiskAxisFill
open SmoothCoordinateFormPullback

variable {d p : ℕ} (K : Finset (Fin (d+1)))

def diagonal (c : E (d+1)) : E (d+1) →L[ℂ] E (d+1) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (d+1) => ℂ) i).smulRight (c i)

theorem diagonal_apply (c v : E (d+1)) (i : Fin (d+1)) :
    diagonal c v i = v i * c i := rfl

def differential (w : E (d+1)) : E (d+1) →L[ℂ] E (d+1) :=
  diagonal (fun i => if i ∈ K then Complex.exp (w i) else 1)

def logarithmicTangent (z : E (d+1)) : E (d+1) →L[ℂ] E (d+1) :=
  diagonal (fun i => if i ∈ K then (z i)⁻¹ else 1)

theorem hasFDerivAt_cover (w : E (d+1)) :
    HasFDerivAt (cover K) (differential K w) w := by
  apply hasFDerivAt_pi''
  intro i
  let L : E (d+1) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  by_cases hi : i ∈ K
  · have h : HasFDerivAt (fun u => Complex.exp (L u))
        ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L w))).comp L) w :=
      (Complex.hasDerivAt_exp (L w)).hasFDerivAt.comp w L.hasFDerivAt
    have he : L.comp (differential K w) =
        (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L w))).comp L := by
      ext v
      change diagonal (fun j => if j ∈ K then Complex.exp (w j) else 1) v i =
        v i * Complex.exp (w i)
      rw [diagonal_apply,if_pos hi]
    simp only [cover,if_pos hi]
    change HasFDerivAt (fun u => Complex.exp (L u)) (L.comp (differential K w)) w
    rw [he]
    exact h
  · have he : L.comp (differential K w) = L := by
      ext v
      change diagonal (fun j => if j ∈ K then Complex.exp (w j) else 1) v i = v i
      simp only [diagonal_apply,if_neg hi,mul_one]
    simp only [cover,if_neg hi]
    change HasFDerivAt L (L.comp (differential K w)) w
    rw [he]
    exact L.hasFDerivAt

theorem real_derivative (w : E (d+1)) :
    fderiv ℝ (cover K) w = (differential K w).restrictScalars ℝ :=
  ((hasFDerivAt_cover K w).restrictScalars ℝ).fderiv

theorem logarithmic_right_inverse (w v : E (d+1)) :
    logarithmicTangent K (cover K w) (differential K w v) = v := by
  funext i
  by_cases hi : i ∈ K
  · simp only [logarithmicTangent,differential,diagonal_apply,cover,if_pos hi]
    rw [mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _),mul_one]
  · simp only [logarithmicTangent,differential,diagonal_apply,if_neg hi,mul_one]

/-- Pulling the corresponding logarithmic form back along the exponential
cover recovers the constant holomorphic alternating form. -/
theorem pull_logarithmic (a : E (d+1) [⋀^Fin p]→L[ℂ] ℂ) (w : E (d+1)) :
    pull (cover K)
      (fun z => (a.compContinuousLinearMap (logarithmicTangent K z)).restrictScalars ℝ) w =
      a.restrictScalars ℝ := by
  ext v
  change a (fun i => logarithmicTangent K (cover K w) ((fderiv ℝ (cover K) w) (v i))) = a v
  rw [real_derivative]
  exact congrArg a (funext (fun i => logarithmic_right_inverse K w (v i)))

#print axioms hasFDerivAt_cover
#print axioms real_derivative
#print axioms pull_logarithmic

end CodexAIGC.PuncturedPolydiskCoverDerivative
