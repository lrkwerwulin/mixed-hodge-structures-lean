import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Extension.Presentation.Submersive

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open MvPolynomial ContinuousLinearMap
open scoped BigOperators

namespace CodexAIGC.AffineAnalyticPoints

variable {ι : Type} [Fintype ι]

/-- The Fréchet differential of evaluation of a polynomial, written using
the ordinary algebraic partial derivatives. -/
def polynomialEvaluationDerivative (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    (ι → ℂ) →L[ℂ] ℂ :=
  ∑ i, eval z (pderiv i p) • ContinuousLinearMap.proj i

theorem polynomialEvaluationDerivative_apply (p : MvPolynomial ι ℂ) (z v : ι → ℂ) :
    polynomialEvaluationDerivative p z v = ∑ i, eval z (pderiv i p) * v i := by
  simp only [polynomialEvaluationDerivative, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem polynomialEvaluationDerivative_mul_X (p : MvPolynomial ι ℂ) (i : ι)
    (z : ι → ℂ) :
    polynomialEvaluationDerivative (p * X i) z =
      eval z p • ContinuousLinearMap.proj i + z i • polynomialEvaluationDerivative p z := by
  classical
  ext v
  simp only [polynomialEvaluationDerivative_apply, add_apply,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Derivation.leibniz, MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_X,
    add_mul, Finset.sum_add_distrib]
  have hdelta : ∑ j, (eval z p * eval z (pderiv j (X i))) * v j = eval z p * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [pderiv_X_of_ne (Ne.symm hj), map_zero, mul_zero, zero_mul]
    · simp
  rw [hdelta, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem hasStrictFDerivAt_polynomialEvaluation (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    HasStrictFDerivAt (fun y => eval y p) (polynomialEvaluationDerivative p z) z := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h0 : polynomialEvaluationDerivative (C a : MvPolynomial ι ℂ) z = 0 := by
      ext v
      simp only [polynomialEvaluationDerivative_apply, pderiv_C, map_zero, zero_mul,
        Finset.sum_const_zero, zero_apply]
    rw [h0]
    have hf : (fun y => eval y (C a : MvPolynomial ι ℂ)) = fun _ : ι → ℂ => a := by
      funext y
      simp only [MvPolynomial.eval_C]
    rw [hf]
    exact hasStrictFDerivAt_const (𝕜 := ℂ) a z
  | add p q hp hq =>
    have h : polynomialEvaluationDerivative (p + q) z =
        polynomialEvaluationDerivative p z + polynomialEvaluationDerivative q z := by
      ext v
      simp only [polynomialEvaluationDerivative_apply, add_apply, map_add, add_mul,
        Finset.sum_add_distrib]
    rw [h]
    have hf : (fun y => eval y (p + q)) = (fun y => eval y p) + (fun y => eval y q) := by
      funext y
      exact eval_add
    rw [hf]
    exact hp.add hq
  | mul_X p i hp =>
    rw [polynomialEvaluationDerivative_mul_X]
    have hf : (fun y => eval y (p * X i)) = (fun y => eval y p) * (fun y => y i) := by
      funext y
      simp only [eval_mul, eval_X, Pi.mul_apply]
    rw [hf]
    exact hp.mul (hasStrictFDerivAt_apply (𝕜 := ℂ) i z)

theorem fderiv_polynomialEvaluation (p : MvPolynomial ι ℂ) (z : ι → ℂ) :
    fderiv ℂ (fun y => eval y p) z = polynomialEvaluationDerivative p z :=
  (hasStrictFDerivAt_polynomialEvaluation p z).hasFDerivAt.fderiv

omit [Fintype ι] in
/-- At every complex point of a standard-smooth presentation the
Jacobian minor specifying the dependent variables has nonzero determinant. -/
theorem submersivePresentation_eval_jacobiMatrix_det_ne_zero
    {S σ : Type} [CommRing S] [Algebra ℂ S] [Fintype σ] [DecidableEq σ]
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (e : S →ₐ[ℂ] ℂ) :
    ((e.comp (MvPolynomial.aeval P.val)).mapMatrix
      P.toPreSubmersivePresentation.jacobiMatrix).det ≠ 0 := by
  have hu := P.jacobian_isUnit.map e
  have h : e P.toPreSubmersivePresentation.jacobian =
      ((e.comp (MvPolynomial.aeval P.val)).mapMatrix
        P.toPreSubmersivePresentation.jacobiMatrix).det := by
    calc
      _ = e (algebraMap P.toPreSubmersivePresentation.Ring S
          P.toPreSubmersivePresentation.jacobiMatrix.det) :=
        congrArg e P.toPreSubmersivePresentation.jacobian_eq_jacobiMatrix_det
      _ = (e.comp (MvPolynomial.aeval P.val)) P.toPreSubmersivePresentation.jacobiMatrix.det :=
        congrArg e (DFunLike.congr_fun P.algebraMap_eq _)
      _ = _ := AlgHom.map_det _ _
  rw [h] at hu
  exact isUnit_iff_ne_zero.mp hu

#print axioms fderiv_polynomialEvaluation
#print axioms submersivePresentation_eval_jacobiMatrix_det_ne_zero

end CodexAIGC.AffineAnalyticPoints
