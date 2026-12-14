import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section
set_option autoImplicit false

open Complex Metric Set
open scoped Real

namespace CodexAIGC.PuncturedCoordinateSubtorus

variable {d p : ℕ} (e : Fin p ↪ Fin d)
  (c z₀ : Fin d → ℂ) (R : Fin p → ℝ)

/-- Use the chosen circle in each selected coordinate and fix the other
coordinates at the ambient base point. -/
def parametrize (θ : Fin p → ℝ) (j : Fin d) : ℂ := by
  classical
  exact if h : j ∈ range e then circleMap (c j) (R h.choose) (2 * π * θ h.choose) else z₀ j

@[simp]
theorem parametrize_on_axis (θ : Fin p → ℝ) (k : Fin p) :
    parametrize e c z₀ R θ (e k) = circleMap (c (e k)) (R k) (2 * π * θ k) := by
  classical
  have h : e k ∈ range e := ⟨k, rfl⟩
  have hk : h.choose = k := e.injective h.choose_spec
  simp only [parametrize, dif_pos h, hk]

theorem parametrize_off_axis (θ : Fin p → ℝ) {j : Fin d} (h : j ∉ range e) :
    parametrize e c z₀ R θ j = z₀ j := by
  classical
  simp only [parametrize, dif_neg h]

theorem parametrize_contDiff {s : WithTop ℕ∞} :
    ContDiff ℝ s (parametrize e c z₀ R) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j ∈ range e
  · obtain ⟨k, rfl⟩ := h
    simp only [parametrize_on_axis]
    have hProj : ContDiff ℝ s (fun x : Fin p → ℝ => x k) :=
      (ContinuousLinearMap.proj k : (Fin p → ℝ) →L[ℝ] ℝ).contDiff
    exact (contDiff_circleMap (c (e k)) (R k)).comp (contDiff_const.mul hProj)
  · simp only [parametrize_off_axis e c z₀ R _ h]
    exact contDiff_const

/-- The parametrization lies in a product of open disks and punctured
disks when every selected circle and every fixed coordinate does. -/
theorem parametrize_mem_pi (U : Fin d → Set ℂ)
    (hCircle : ∀ k, sphere (c (e k)) |R k| ⊆ U (e k))
    (hFixed : ∀ j, j ∉ range e → z₀ j ∈ U j)
    (θ : Fin p → ℝ) : parametrize e c z₀ R θ ∈ univ.pi U := by
  intro j _
  by_cases h : j ∈ range e
  · obtain ⟨k, rfl⟩ := h
    rw [parametrize_on_axis]
    exact hCircle k (circleMap_mem_sphere' _ _ _)
  · rw [parametrize_off_axis e c z₀ R _ h]
    exact hFixed j h

/-- Adding one turn in any selected coordinate leaves the actual map unchanged. -/
theorem parametrize_add_axis (θ : Fin p → ℝ) (k : Fin p) :
    parametrize e c z₀ R (θ + Pi.single k 1) = parametrize e c z₀ R θ := by
  classical
  ext j
  by_cases h : j ∈ range e
  · obtain ⟨l, rfl⟩ := h
    simp only [parametrize_on_axis, Pi.add_apply]
    by_cases hl : l = k
    · subst l
      rw [Pi.single_eq_same, mul_add, mul_one]
      exact periodic_circleMap _ _ _
    · simp [Pi.single_eq_of_ne hl]
  · simp only [parametrize_off_axis e c z₀ R _ h]

/-- On a chosen axis the pullback of the logarithmic differential of
the centered coordinate is the constant angular differential. -/
theorem logarithmic_derivative_on_axis (θ v : Fin p → ℝ) (k : Fin p) (hR : R k ≠ 0) :
    (fderiv ℝ (parametrize e c z₀ R) θ v (e k)) /
        (parametrize e c z₀ R θ (e k) - c (e k)) =
      ((v k * (2 * π) : ℝ) : ℂ) * I := by
  have hAll : ∀ j : Fin d, DifferentiableAt ℝ (fun θ => parametrize e c z₀ R θ j) θ := fun j =>
    (((ContinuousLinearMap.proj j : (Fin d → ℂ) →L[ℝ] ℂ)).differentiable.comp
      ((parametrize_contDiff e c z₀ R (s := 1)).differentiable one_ne_zero)).differentiableAt
  rw [fderiv_pi hAll]
  change fderiv ℝ (fun θ => parametrize e c z₀ R θ (e k)) θ v /
    (parametrize e c z₀ R θ (e k) - c (e k)) = _
  simp only [parametrize_on_axis]
  have hd : HasDerivAt (fun t : ℝ => circleMap (c (e k)) (R k) (2 * π * t))
      ((2 * π) • (circleMap 0 (R k) (2 * π * θ k) * I)) (θ k) :=
    (hasDerivAt_circleMap _ _ _).scomp _ (hasDerivAt_const_mul _)
  let L : (Fin p → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
  have hPoint : L θ = θ k := rfl
  have hdL : HasDerivAt (fun t : ℝ => circleMap (c (e k)) (R k) (2 * π * t))
      ((2 * π) • (circleMap 0 (R k) (2 * π * θ k) * I)) (L θ) := by
    rw [hPoint]
    exact hd
  have he := (hdL.hasFDerivAt.comp θ L.hasFDerivAt).fderiv
  change fderiv ℝ (fun θ : Fin p → ℝ => circleMap (c (e k)) (R k) (2 * π * θ k)) θ = _ at he
  rw [he]
  change v k • ((2 * π) • (circleMap 0 (R k) (2 * π * θ k) * I)) /
    (circleMap (c (e k)) (R k) (2 * π * θ k) - c (e k)) = _
  have hCircle : circleMap 0 (R k) (2 * π * θ k) ≠ 0 := by
    intro he
    have hNorm : |R k| = 0 := by
      rw [← norm_circleMap_zero, he, norm_zero]
    exact hR (abs_eq_zero.mp hNorm)
  rw [show circleMap (c (e k)) (R k) (2 * π * θ k) - c (e k) =
    circleMap 0 (R k) (2 * π * θ k) by simp [circleMap]]
  rw [smul_smul, Complex.real_smul]
  field_simp [hCircle] <;> ring

#print axioms parametrize_contDiff
#print axioms parametrize_mem_pi
#print axioms parametrize_add_axis
#print axioms logarithmic_derivative_on_axis

end CodexAIGC.PuncturedCoordinateSubtorus