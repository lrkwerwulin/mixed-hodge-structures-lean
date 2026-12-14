import CodexAIGCCubicalStokesBochner

/-! Cubical Stokes needs smooth coefficients only on an actual open
neighborhood of the closed box. No smooth extension outside that domain
or integral conclusion is supplied as a hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open scoped BigOperators ContDiff
open BoxIntegral MeasureTheory Set
namespace CodexAIGC.MixedHodge.SmoothSingular

theorem cubeDeletedCoefficient_contDiffOn {n : ℕ}
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    {U : Set (Fin (n+1) → ℝ)} (hη : ContDiffOn ℝ ∞ η U) (i : Fin (n+1)) :
    ContDiffOn ℝ ∞ (cubeDeletedCoefficient η i) U :=
  (ContinuousAlternatingMap.apply ℝ (Fin (n+1) → ℝ) ℝ
    (i.removeNth (cubeCoordinateFrame n))).contDiff.comp_contDiffOn hη

theorem cubicalStokes_bochner_neighborhood {n : ℕ} (B : Box (Fin (n+1)))
    (η : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) [⋀^Fin n]→L[ℝ] ℝ)
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U) (hBU : B.Icc ⊆ U)
    (hη : ContDiffOn ℝ ∞ η U) :
    (∫ x in (B : Set (Fin (n+1) → ℝ)), extDeriv η x (cubeCoordinateFrame n)) =
      cubicalBoundaryBochnerIntegral B η := by
  have hdU (x : Fin (n+1) → ℝ) (hx : x ∈ U) : DifferentiableAt ℝ η x :=
    (hη.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hd : ∀ x ∈ B.Icc, DifferentiableAt ℝ η x := fun x hx => hdU x (hBU hx)
  have hcoeff (i : Fin (n+1)) := cubeDeletedCoefficient_contDiffOn η hη i
  have hc : ContinuousOn (fun x => extDeriv η x (cubeCoordinateFrame n)) B.Icc := by
    have hs : ContinuousOn (fun x => ∑ i : Fin (n+1), (-1 : ℝ)^i.val •
        fderiv ℝ (cubeDeletedCoefficient η i) x (Pi.single i 1)) U :=
      continuousOn_finsetSum _ (fun i _ =>
        ((hcoeff i).continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply
          continuousOn_const |>.const_smul _)
    apply (hs.mono hBU).congr
    intro x hx
    have h := extDeriv_apply (hd x hx) (cubeCoordinateFrame n)
    change _ = ∑ i : Fin (n+1), (-1 : ℝ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth (cubeCoordinateFrame n))) x
        (cubeCoordinateFrame n i)
    simpa only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
  rw [←gpIntegral_eq_bochner B _ hc,cubicalStokes_integral_eq B η hd]
  unfold cubicalBoundaryIntegral cubicalBoundaryBochnerIntegral
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [gpIntegral_eq_bochner, gpIntegral_eq_bochner]
  · exact Box.continuousOn_face_Icc ((hcoeff i).continuousOn.mono hBU)
      (Set.left_mem_Icc.mpr (B.lower_le_upper i))
  · exact Box.continuousOn_face_Icc ((hcoeff i).continuousOn.mono hBU)
      (Set.right_mem_Icc.mpr (B.lower_le_upper i))

end CodexAIGC.MixedHodge.SmoothSingular
