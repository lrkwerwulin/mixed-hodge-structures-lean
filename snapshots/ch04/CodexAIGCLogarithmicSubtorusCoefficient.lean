import CodexAIGCPuncturedCoordinateSubtorus
import CodexAIGCAngularExactFormPeriod
import CodexAIGCLogarithmicCoordinateConeFormula

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Real BigOperators

namespace CodexAIGC.LogarithmicSubtorusCoefficient

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
open PuncturedCoordinateSubtorus

variable {d p : ℕ} (e : Fin p ↪ Fin d) (z₀ : E d) (R : Fin p → ℝ)

private abbrev constant : ℂ := (↑(2 * Real.pi : ℝ) : ℂ) * Complex.I

private abbrev γ := parametrize e 0 z₀ R

private theorem fderiv_off_axis (θ v : Fin p → ℝ) {j : Fin d} (hj : j ∉ range e) :
    fderiv ℝ (γ e z₀ R) θ v j = 0 := by
  have hγ := (parametrize_contDiff e 0 z₀ R (s := 1)).differentiable one_ne_zero θ
  have h := congrArg (fun L : (Fin p → ℝ) →L[ℝ] ℂ => L v) (fderiv_apply hγ j)
  rw [show (fun θ => γ e z₀ R θ j) = fun _ => z₀ j from
    funext (fun θ => parametrize_off_axis e 0 z₀ R θ hj), fderiv_const_apply] at h
  simpa only [zero_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,γ] using h.symm

/-- The real tangent directions of the subtorus are the complex logarithmic
frame vectors multiplied by the common angular constant. -/
theorem tangent_frame (K : Finset (Fin d)) (hK : ∀ k, e k ∈ K)
    (hR : ∀ k, R k ≠ 0) (θ : Fin p → ℝ) (i : Fin p) :
    fderiv ℝ (γ e z₀ R) θ (AngularCubeIntegral.frame p i) =
      constant • frame K (e i) (γ e z₀ R θ) := by
  funext j
  rw [frame_eq_smul K (e i), if_pos (hK i)]
  by_cases hJ : j ∈ range e
  · obtain ⟨k,rfl⟩ := hJ
    have hne : γ e z₀ R θ (e k) ≠ 0 := by
      change parametrize e 0 z₀ R θ (e k) ≠ 0
      rw [parametrize_on_axis]
      intro hz
      apply hR k
      apply abs_eq_zero.mp
      change circleMap (0 : ℂ) (R k) (2 * π * θ k) = 0 at hz
      have hNorm := norm_circleMap_zero (R k) (2 * π * θ k)
      rw [hz,norm_zero] at hNorm
      exact hNorm.symm
    have hLog := logarithmic_derivative_on_axis e 0 z₀ R θ
      (AngularCubeIntegral.frame p i) k (hR k)
    simp only [Pi.zero_apply, sub_zero] at hLog
    have hDifferential := (div_eq_iff hne).mp hLog
    change fderiv ℝ (parametrize e 0 z₀ R) θ (AngularCubeIntegral.frame p i) (e k) = _
    rw [hDifferential]
    by_cases hk : k = i
    · subst k
      simp [AngularCubeIntegral.frame,normal,constant, mul_assoc, mul_comm, mul_left_comm]
    · have he : e k ≠ e i := fun h => hk (e.injective h)
      simp [AngularCubeIntegral.frame,normal,Pi.single_eq_of_ne hk,Pi.single_eq_of_ne he]
  · rw [fderiv_off_axis e z₀ R θ _ hJ]
    have hj : j ≠ e i := fun he => hJ ⟨i,he.symm⟩
    simp [normal,Pi.single_eq_of_ne hj]

/-- Evaluating the original form on the subtorus tangent tuple reads its
actual logarithmic frame coefficient. -/
theorem value (K : Finset (Fin d)) (hK : ∀ k, e k ∈ K) (hR : ∀ k, R k ≠ 0)
    (ω : E d → Form d p) (θ : Fin p → ℝ) :
    ((ω (γ e z₀ R θ)).restrictScalars ℝ)
      (fun i => fderiv ℝ (γ e z₀ R) θ (AngularCubeIntegral.frame p i)) =
        constant ^ p * coefficient K ω e (γ e z₀ R θ) := by
  change ω (γ e z₀ R θ) (fun i => fderiv ℝ (γ e z₀ R) θ (AngularCubeIntegral.frame p i)) = _
  rw [show (fun i => fderiv ℝ (γ e z₀ R) θ (AngularCubeIntegral.frame p i)) =
    (fun i => constant • frame K (e i) (γ e z₀ R θ)) from
      funext (tangent_frame e z₀ R K hK hR θ)]
  simpa [coefficient] using (ω (γ e z₀ R θ)).map_smul_univ
    (fun _ => constant) (fun i => frame K (e i) (γ e z₀ R θ))

#print axioms tangent_frame
#print axioms value

end CodexAIGC.LogarithmicSubtorusCoefficient