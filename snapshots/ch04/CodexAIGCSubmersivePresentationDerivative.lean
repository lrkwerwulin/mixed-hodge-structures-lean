import CodexAIGCMvPolynomialEvaluationDerivative
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open MvPolynomial ContinuousLinearMap
open scoped BigOperators Matrix

namespace CodexAIGC.AffineAnalyticPoints

variable {ι σ : Type} [Fintype σ]

attribute [local instance] Classical.propDecidable

/-- Insert the dependent variables in the coordinates selected by the
standard-smooth presentation. -/
def dependentVariables (i : σ → ι) : (σ → ℂ) →L[ℂ] (ι → ℂ) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (Pi.single (i j) (1 : ℂ))

private theorem dependentVariables_apply (i : σ → ι) (v : σ → ℂ) (k : ι) :
    dependentVariables i v k = ∑ j : σ, if i j = k then v j else 0 := by
  simp only [dependentVariables, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i j = k
  · simp [h]
  · simp [h]

variable {S : Type} [Fintype ι] [CommRing S] [Algebra ℂ S]

variable (P : Algebra.SubmersivePresentation ℂ S ι σ) (e : S →ₐ[ℂ] ℂ)

/-- Evaluate the defining relations after varying the dependent
coordinates at the given complex point. -/
def dependentRelationValues (v : σ → ℂ) : σ → ℂ :=
  fun j => eval ((fun i => e (P.val i)) + dependentVariables P.map v) (P.relation j)

private def relationDifferential (z : ι → ℂ) : (ι → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi (fun j => polynomialEvaluationDerivative (P.relation j) z)

private def dependentRelationDifferential : (σ → ℂ) →L[ℂ] (σ → ℂ) :=
  (relationDifferential P (fun i => e (P.val i))).comp (dependentVariables P.map)

theorem hasStrictFDerivAt_dependentRelationValues :
    HasStrictFDerivAt (dependentRelationValues P e) (dependentRelationDifferential P e) 0 := by
  let z : ι → ℂ := fun i => e (P.val i)
  let i := dependentVariables P.map
  let g : (σ → ℂ) → (ι → ℂ) := fun v => z + i v
  let F : (ι → ℂ) → (σ → ℂ) := fun v j => eval v (P.relation j)
  have hg : HasStrictFDerivAt g i 0 := by
    change HasStrictFDerivAt ((fun _ : σ → ℂ => z) + (i : (σ → ℂ) → (ι → ℂ))) i 0
    simpa only [zero_add] using
      (hasStrictFDerivAt_const (𝕜 := ℂ) z (0 : σ → ℂ)).add
        (i.hasStrictFDerivAt (x := (0 : σ → ℂ)))
  have hF : HasStrictFDerivAt F (relationDifferential P z) (g 0) := by
    change HasStrictFDerivAt F (relationDifferential P z) (z + i 0)
    rw [map_zero, add_zero]
    exact hasStrictFDerivAt_pi.mpr (fun j => hasStrictFDerivAt_polynomialEvaluation (P.relation j) z)
  exact hF.comp 0 hg

variable [DecidableEq σ]

private abbrev evaluatedJacobian :
    Matrix σ σ ℂ :=
  (e.comp (MvPolynomial.aeval P.val)).mapMatrix P.toPreSubmersivePresentation.jacobiMatrix

private theorem dependentRelationDifferential_apply (v : σ → ℂ) (j : σ) :
    dependentRelationDifferential P e v j =
      ((evaluatedJacobian P e).transpose *ᵥ v) j := by
  let z : ι → ℂ := fun i => e (P.val i)
  change polynomialEvaluationDerivative (P.relation j) z (dependentVariables P.map v) =
    ((evaluatedJacobian P e).transpose *ᵥ v) j
  rw [polynomialEvaluationDerivative_apply]
  simp only [dependentVariables_apply, Finset.mul_sum, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (P.map k)]
  · have hm : evaluatedJacobian P e k j = eval z (pderiv (P.map k) (P.relation j)) := by
      change (e.comp (MvPolynomial.aeval P.val))
        (P.toPreSubmersivePresentation.jacobiMatrix k j) = _
      rw [P.toPreSubmersivePresentation.jacobiMatrix_apply, MvPolynomial.comp_aeval]
      rfl
    simp [hm]
  · intro l _ hl
    rw [if_neg (Ne.symm hl), mul_zero]
  · simp

/-- The actual strict derivative of the relations in their dependent
variables is invertible at every complex point of the presentation. -/
theorem fderiv_dependentRelationValues_bijective :
    Function.Bijective (fderiv ℂ (dependentRelationValues P e) 0) := by
  rw [(hasStrictFDerivAt_dependentRelationValues P e).hasFDerivAt.fderiv]
  let M := (evaluatedJacobian P e).transpose
  let L := Matrix.toLin' M
  have hm : IsUnit M.det := isUnit_iff_ne_zero.mpr (by
    dsimp only [M]
    rw [Matrix.det_transpose]
    exact submersivePresentation_eval_jacobiMatrix_det_ne_zero P e)
  let b : Module.Basis σ ℂ (σ → ℂ) := Pi.basisFun ℂ σ
  have hL : IsUnit (LinearMap.toMatrix b b L).det := by
    change IsUnit (LinearMap.toMatrix' (Matrix.toLin' M)).det
    rw [LinearMap.toMatrix'_toLin']
    exact hm
  let E := LinearEquiv.ofIsUnitDet hL
  have hEq : (dependentRelationDifferential P e : (σ → ℂ) → (σ → ℂ)) = E := by
    funext v j
    change dependentRelationDifferential P e v j = (Matrix.toLin' M v) j
    rw [Matrix.toLin'_apply]
    exact dependentRelationDifferential_apply P e v j
  rw [hEq]
  exact E.bijective

#print axioms hasStrictFDerivAt_dependentRelationValues
#print axioms fderiv_dependentRelationValues_bijective

end CodexAIGC.AffineAnalyticPoints
