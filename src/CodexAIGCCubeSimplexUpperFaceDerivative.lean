import CodexAIGCCubeSimplexCollapsedDerivative

/-! Upper faces other than the first have an actual zero tangent column.
This is derived from the polynomial parametrization, without a rank hypothesis. -/
noncomputable section
open scoped ContDiff
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeFaceInsert_contDiff (n : ℕ) (i : Fin (n+2)) (a : ℝ) :
    ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ =>
      (i.insertNth (α := fun _ => ℝ) a x : Fin (n+2) → ℝ)) := by
  apply contDiff_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Fin.insertNth_apply_same] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin (n+1) → ℝ => a))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [Fin.insertNth_apply_succAbove] using
      (contDiff_apply ℝ ℝ k : ContDiff ℝ ∞ (fun x : Fin (n+1) → ℝ => x k))

theorem cubeSimplexPolynomial_upperFace_update (n : ℕ)
    (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i)
    (x : Fin (n+1) → ℝ) (t : ℝ) :
    cubeSimplexPolynomial (n+2) (i.insertNth 1 (Function.update x 0 t)) =
      cubeSimplexPolynomial (n+2) (i.insertNth 1 x) := by
  rw [Fin.insertNth_update]
  have hz : i.succAbove (0 : Fin (n+1)) = 0 :=
    Fin.succAbove_ne_zero_zero (ne_of_gt hi)
  rw [hz]
  apply cubeSimplexPolynomial_update_zero_of_one (n+1) _ i hi
  exact Fin.insertNth_apply_same (α := fun _ => ℝ) i 1 x

theorem cubeSimplexPolynomial_upperFace_zeroColumn (n : ℕ)
    (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i)
    (x : Fin (n+1) → ℝ) :
    fderiv ℝ (fun y : Fin (n+1) → ℝ =>
      cubeSimplexPolynomial (n+2) (i.insertNth 1 y)) x (Pi.single 0 1) = 0 := by
  have hd : DifferentiableAt ℝ
      (fun y : Fin (n+1) → ℝ => cubeSimplexPolynomial (n+2) (i.insertNth 1 y)) x :=
    (((cubeSimplexPolynomial_contDiff (n+2)).comp
      (cubeFaceInsert_contDiff n i 1)).differentiable (by simp)) x
  exact fderiv_single_eq_zero_of_update_invariant _ x 0 hd
    (cubeSimplexPolynomial_upperFace_update n i hi x)

theorem cubeSimplexPolynomial_upperFace_pullback_zero (n : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin (n+2)) (hi : (0 : Fin (n+2)) < i)
    (σ : (Fin (n+3) → ℝ) → F)
    (η : F → F [⋀^Fin (n+1)]→L[ℝ] ℝ) (x : Fin (n+1) → ℝ) :
    η (σ (cubeSimplexPolynomial (n+2) (i.insertNth 1 x)))
      (fun j : Fin (n+1) => fderiv ℝ
        (fun y : Fin (n+1) → ℝ => σ (cubeSimplexPolynomial (n+2) (i.insertNth 1 y)))
        x (Pi.single j 1)) = 0 := by
  apply ContinuousAlternatingMap.map_coord_zero _ 0
  by_cases hd : DifferentiableAt ℝ
      (fun y : Fin (n+1) → ℝ => σ (cubeSimplexPolynomial (n+2) (i.insertNth 1 y))) x
  · apply fderiv_single_eq_zero_of_update_invariant _ x 0 hd
    intro t
    rw [cubeSimplexPolynomial_upperFace_update n i hi x t]
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

end CodexAIGC.MixedHodge.SmoothSingular
