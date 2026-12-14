import CodexAIGCSmoothSingularSimplexRestriction
import CodexAIGCCubeSimplexFaceEquations

/-! Native affine simplex face maps are literal zero-coordinate insertions. -/
noncomputable section
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem simplexAmbientMap_succAbove (n : ℕ) (i : Fin (n+2))
    (x : Fin (n+1) → ℝ) :
    simplexAmbientMap i.succAbove x = i.insertNth (α := fun _ => ℝ) 0 x := by
  ext j
  change FunOnFinite.linearMap ℝ ℝ i.succAbove x j = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases hj : j = i
  · subst j
    simp [Fin.succAbove_ne]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [Fin.succAbove_right_inj, Fin.insertNth_apply_succAbove]
    have he : Finset.univ.filter (fun l : Fin (n+1) => l = k) = {k} := by
      ext l
      simp
    rw [he]
    simp

theorem simplexAmbientMap_lowerCubeFace (n : ℕ) (i : Fin (n+1))
    (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) (i.insertNth 0 x) =
      simplexAmbientMap i.succ.succAbove (cubeSimplexPolynomial n x) := by
  rw [simplexAmbientMap_succAbove]
  exact cubeSimplexPolynomial_lowerFace n i x

theorem simplexAmbientMap_upperCubeFace (n : ℕ) (x : Fin n → ℝ) :
    cubeSimplexPolynomial (n+1) ((0 : Fin (n+1)).insertNth 1 x) =
      simplexAmbientMap (0 : Fin (n+2)).succAbove (cubeSimplexPolynomial n x) := by
  rw [simplexAmbientMap_succAbove]
  exact cubeSimplexPolynomial_upperZeroFace n x

theorem cubeLowerFace_signedCoefficient (i : ℕ) (c : ℝ) :
    -((-1 : ℝ)^i * c) = (-1 : ℝ)^(i+1) * c := by
  rw [pow_succ]
  ring

end CodexAIGC.MixedHodge.SmoothSingular
