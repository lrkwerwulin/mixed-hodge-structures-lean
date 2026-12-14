import CodexAIGCCubicalStokes

/-! Continuous coefficient functions identify genuine GP box integrals
with Bochner set integrals. Applied to a globally smooth form this gives
Bochner cubical Stokes; neighborhood smoothness is a later refinement. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ContDiff
open BoxIntegral MeasureTheory Set
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem gpIntegral_eq_bochner {n : ℕ} (B : Box (Fin n))
    (f : (Fin n → ℝ) → ℝ) (hf : ContinuousOn f B.Icc) :
    BoxIntegral.integral B IntegrationParams.GP f BoxAdditiveMap.volume =
      ∫ x in (B : Set (Fin n → ℝ)), f x := by
  have h := hf.hasBoxIntegral (volume : Measure (Fin n → ℝ)) IntegrationParams.GP
  exact h.integral_eq

def cubicalBoundaryBochnerIntegral {n : ℕ} (B : Box (Fin (n+1)))
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (n+1), (-1 : ℝ)^i.val •
    ((∫ x in (B.face i : Set (Fin n → ℝ)),
        cubeDeletedCoefficient η i (i.insertNth (B.upper i) x)) -
      ∫ x in (B.face i : Set (Fin n → ℝ)),
        cubeDeletedCoefficient η i (i.insertNth (B.lower i) x))

theorem cubeDeletedCoefficient_contDiff {n : ℕ}
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η) (i : Fin (n+1)) :
    ContDiff ℝ ∞ (cubeDeletedCoefficient η i) :=
  (ContinuousAlternatingMap.apply ℝ (Fin (n+1) → ℝ) ℝ
    (i.removeNth (cubeCoordinateFrame n))).contDiff.comp hη

theorem cubicalStokes_bochner {n : ℕ} (B : Box (Fin (n+1)))
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η) :
    (∫ x in (B : Set (Fin (n+1) → ℝ)), extDeriv η x (cubeCoordinateFrame n)) =
      cubicalBoundaryBochnerIntegral B η := by
  have hd : ∀ x ∈ B.Icc, DifferentiableAt ℝ η x :=
    fun x _ => (hη.differentiable (by simp)) x
  have hc : Continuous (fun x => extDeriv η x (cubeCoordinateFrame n)) := by
    have hcoe (i : Fin (n+1)) : Continuous (fun x => (-1 : ℝ)^i.val •
        fderiv ℝ (cubeDeletedCoefficient η i) x (Pi.single i 1)) :=
      ((cubeDeletedCoefficient_contDiff η hη i).continuous_fderiv (by simp)).clm_apply
        continuous_const |>.const_smul _
    have he : (fun x => extDeriv η x (cubeCoordinateFrame n)) =
        fun x => ∑ i : Fin (n+1), (-1 : ℝ)^i.val •
          fderiv ℝ (cubeDeletedCoefficient η i) x (Pi.single i 1) := by
      funext x
      have h := extDeriv_apply ((hη.differentiable (by simp)) x) (cubeCoordinateFrame n)
      change _ = ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
        fderiv ℝ (fun y => η y (i.removeNth (cubeCoordinateFrame n))) x
          (cubeCoordinateFrame n i)
      simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    rw [he]
    exact continuous_finsetSum _ (fun i _ => hcoe i)
  rw [←gpIntegral_eq_bochner B _ hc.continuousOn,cubicalStokes_integral_eq B η hd]
  unfold cubicalBoundaryIntegral cubicalBoundaryBochnerIntegral
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [gpIntegral_eq_bochner, gpIntegral_eq_bochner]
  · exact Box.continuousOn_face_Icc (cubeDeletedCoefficient_contDiff η hη i).continuous.continuousOn
      (Set.left_mem_Icc.mpr (B.lower_le_upper i))
  · exact Box.continuousOn_face_Icc (cubeDeletedCoefficient_contDiff η hη i).continuous.continuousOn
      (Set.right_mem_Icc.mpr (B.lower_le_upper i))

end CodexAIGC.MixedHodge.SmoothSingular

