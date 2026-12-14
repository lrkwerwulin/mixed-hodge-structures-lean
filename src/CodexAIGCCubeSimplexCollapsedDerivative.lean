import CodexAIGCCubeSimplexUpperFace

/-! An actual coordinate-invariant map has zero derivative in that
coordinate direction. Applied to the polynomial map at an upper face,
this supplies a zero column without assuming a rank conclusion. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem fderiv_single_eq_zero_of_update_invariant
    {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : (ι → ℝ) → G) (x : ι → ℝ) (i : ι)
    (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ t : ℝ, f (Function.update x i t) = f x) :
    fderiv ℝ f x (Pi.single i 1) = 0 := by
  have hc : HasFDerivAt (fun t : ℝ => f (Function.update x i t))
      ((fderiv ℝ f x).comp (ContinuousLinearMap.pi
        (Pi.single i (ContinuousLinearMap.id ℝ ℝ)))) (x i) := by
    have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      simpa only [Function.update_eq_self] using hf.hasFDerivAt
    exact hf'.comp (x i) (hasFDerivAt_update (𝕜 := ℝ) (i := i) x (x i))
  have he : (fun t : ℝ => f (Function.update x i t)) = fun _ => f x := by
    funext t
    exact hinv t
  have hz : HasFDerivAt (fun t : ℝ => f (Function.update x i t))
      (0 : ℝ →L[ℝ] G) (x i) := by
    rw [he]
    exact hasFDerivAt_const (𝕜 := ℝ) _ _
  have h := congrArg (fun L : ℝ →L[ℝ] G => L 1) (hc.unique hz)
  have hp : (ContinuousLinearMap.pi
      (Pi.single i (ContinuousLinearMap.id ℝ ℝ))) 1 =
      (Pi.single i (1 : ℝ) : ι → ℝ) := by
    funext j
    by_cases hj : j = i <;>
      simp [ContinuousLinearMap.pi_apply, hj]
  simpa only [ContinuousLinearMap.comp_apply, zero_apply, hp] using h

theorem cubeSimplexPolynomial_fderiv_zero_of_one (n : ℕ)
    (x : Fin (n+1) → ℝ) (i : Fin (n+1)) (hi : (0 : Fin (n+1)) < i)
    (hxi : x i = 1) :
    fderiv ℝ (cubeSimplexPolynomial (n+1)) x (Pi.single 0 1) = 0 := by
  apply fderiv_single_eq_zero_of_update_invariant
  · exact ((cubeSimplexPolynomial_contDiff (n+1)).differentiable (by simp)) x
  · exact cubeSimplexPolynomial_update_zero_of_one n x i hi hxi

end CodexAIGC.MixedHodge.SmoothSingular
