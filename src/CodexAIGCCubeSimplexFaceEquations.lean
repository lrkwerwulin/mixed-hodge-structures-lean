import CodexAIGCCubeSimplexFaceProducts

/-! The ordered cubical parametrization restricts to the actual affine
simplex face insertions. No face compatibility is supplied as an input. -/
noncomputable section
open scoped BigOperators
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeSimplexPolynomial_lowerFace (n : ℕ) (i : Fin (n+1))
    (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) (i.insertNth 0 x) =
      i.succ.insertNth 0 (cubeSimplexPolynomial n x) := by
  apply funext
  rw [Fin.forall_iff_succAbove i.succ]
  constructor
  · simpa only [Fin.insertNth_apply_same] using
      cubeSimplexPolynomial_lowerFace_deletedCoordinate n i x
  · intro j
    rw [Fin.insertNth_apply_succAbove]
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa only [Fin.succ_succAbove_zero, Fin.insertNth_apply_succAbove] using
        cubeSimplexPolynomial_lowerFace_zeroCoordinate n i x
    · simpa only [Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove] using
        cubeSimplexPolynomial_lowerFace_keptCoordinate n i x k

theorem cubeSimplexPolynomial_upperZeroFace (n : ℕ) (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) ((0 : Fin (n+1)).insertNth 1 x) =
      (0 : Fin (n+2)).insertNth 0 (cubeSimplexPolynomial n x) := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [cubeSimplexPolynomial, Fin.prod_univ_succ]
  · refine Fin.cases ?_ (fun k => ?_) k
    · change (1 : ℝ) * ((Finset.univ.filter (fun l : Fin (n+1) => 0 < l)).prod
          (fun l => 1 - (0 : Fin (n+1)).insertNth (α := fun _ => ℝ) 1 x l)) =
        ∏ l : Fin n, (1-x l)
      simp [Finset.prod_filter, Fin.prod_univ_succ]
    · simp [cubeSimplexPolynomial, Finset.prod_filter, Fin.prod_univ_succ]

end CodexAIGC.MixedHodge.SmoothSingular
