import CodexAIGCCubeSimplexPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! Actual two-dimensional face geometry of the polynomial cubical
parametrization. The upper second cubical edge is a constant map, so its
derivative vanishes. The three other edges carry the triangle boundary. -/
noncomputable section
open scoped ContDiff
namespace CodexAIGC.MixedHodge.SmoothSingular

def triangleCubePolynomial (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(1-x 0)*(1-x 1), x 0*(1-x 1), x 1]

theorem triangleCubePolynomial_eq_cubeSimplexPolynomial (x : Fin 2 → ℝ) :
    triangleCubePolynomial x = cubeSimplexPolynomial 2 x := by
  have h0 : Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [triangleCubePolynomial, cubeSimplexPolynomial, Finset.univ_fin2]
  · simp only [cubeSimplexPolynomial, Fin.cases_succ]
    fin_cases j <;> simp [triangleCubePolynomial, h0, h1]

theorem triangleCubePolynomial_lower_zero (t : ℝ) :
    triangleCubePolynomial ![0,t] = ![1-t,0,t] := by
  ext i
  fin_cases i <;> simp [triangleCubePolynomial]

theorem triangleCubePolynomial_upper_zero (t : ℝ) :
    triangleCubePolynomial ![1,t] = ![0,1-t,t] := by
  ext i
  fin_cases i <;> simp [triangleCubePolynomial]

theorem triangleCubePolynomial_lower_one (t : ℝ) :
    triangleCubePolynomial ![t,0] = ![1-t,t,0] := by
  ext i
  fin_cases i <;> simp [triangleCubePolynomial]

theorem triangleCubePolynomial_upper_one (t : ℝ) :
    triangleCubePolynomial ![t,1] = ![0,0,1] := by
  ext i
  fin_cases i <;> simp [triangleCubePolynomial]

theorem triangleCubePolynomial_upper_one_fderiv (t : ℝ) :
    fderiv ℝ (fun x : ℝ => triangleCubePolynomial ![x,1]) t = 0 := by
  have h : (fun x : ℝ => triangleCubePolynomial ![x,1]) = fun _ => ![(0:ℝ),0,1] := by
    funext x
    exact triangleCubePolynomial_upper_one x
  rw [h,fderiv_const_apply]

theorem triangleCubePolynomial_upper_one_pullback_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : (Fin 3 → ℝ) → F) (η : F → F [⋀^Fin 1]→L[ℝ] ℝ) (t : ℝ) :
    η (σ (triangleCubePolynomial ![t,1]))
      (fun _ : Fin 1 => fderiv ℝ (fun x : ℝ => σ (triangleCubePolynomial ![x,1])) t 1) = 0 := by
  have h : (fun x : ℝ => σ (triangleCubePolynomial ![x,1])) =
      fun _ => σ ![(0:ℝ),0,1] := by
    funext x
    rw [triangleCubePolynomial_upper_one]
  rw [h,fderiv_const_apply]
  exact (η (σ (triangleCubePolynomial ![t,1]))).map_coord_zero 0 rfl

end CodexAIGC.MixedHodge.SmoothSingular

