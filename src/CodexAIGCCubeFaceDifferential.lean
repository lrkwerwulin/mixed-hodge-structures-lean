import CodexAIGCCubeSimplexUpperFaceDerivative
import CodexAIGCCubicalStokes

/-! The actual affine face insertion has the canonical deleted-coordinate
differential. Pullback coefficients therefore match deleted-frame traces. -/
noncomputable section
namespace CodexAIGC.MixedHodge.SmoothSingular

def cubeFaceDerivative (n : ℕ) (i : Fin (n+1)) :
    (Fin n → ℝ) →L[ℝ] (Fin (n+1) → ℝ) :=
  ContinuousLinearMap.pi (i.insertNth
    (α := fun _ => (Fin n → ℝ) →L[ℝ] ℝ) 0
    (fun k => ContinuousLinearMap.proj k))

theorem cubeFaceInsert_hasFDerivAt (n : ℕ) (i : Fin (n+1)) (a : ℝ)
    (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ =>
      i.insertNth (α := fun _ => ℝ) a y) (cubeFaceDerivative n i) x := by
  apply hasFDerivAt_pi.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [cubeFaceDerivative, Fin.insertNth_apply_same] using
      (hasFDerivAt_const (𝕜 := ℝ) a x)
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simpa only [cubeFaceDerivative, Fin.insertNth_apply_succAbove] using
      (hasFDerivAt_apply k x : HasFDerivAt
        (fun y : Fin n → ℝ => y k) (ContinuousLinearMap.proj k) x)

theorem cubeFaceDerivative_apply (n : ℕ) (i : Fin (n+1)) (v : Fin n → ℝ) :
    cubeFaceDerivative n i v = i.insertNth (α := fun _ => ℝ) 0 v := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [cubeFaceDerivative, ContinuousLinearMap.pi_apply]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [cubeFaceDerivative, ContinuousLinearMap.pi_apply]

theorem cubeFaceDerivative_coordinate (n : ℕ) (i : Fin (n+1)) (k : Fin n) :
    cubeFaceDerivative n i (Pi.single k 1) = Pi.single (i.succAbove k) 1 := by
  rw [cubeFaceDerivative_apply]
  ext j
  by_cases hj : j = i
  · subst j
    simp [Fin.ne_succAbove]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Pi.single_apply]

theorem cubeFace_deletedCoefficient (n : ℕ) (i : Fin (n+1))
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (a : ℝ) (x : Fin n → ℝ) :
    η (i.insertNth a x)
      (fun k => fderiv ℝ (fun y : Fin n → ℝ => i.insertNth a y) x (Pi.single k 1)) =
      cubeDeletedCoefficient η i (i.insertNth a x) := by
  rw [(cubeFaceInsert_hasFDerivAt n i a x).fderiv]
  congr 1
  funext k
  exact cubeFaceDerivative_coordinate n i k

end CodexAIGC.MixedHodge.SmoothSingular
