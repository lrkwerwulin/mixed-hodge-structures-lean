import CodexAIGCAngularExactFormPeriod
import CodexAIGCContinuousAlternatingPullbackSmooth
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
set_option autoImplicit false

open scoped ContDiff

namespace CodexAIGC.AngularPullbackPeriod

open AngularCubeIntegral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private theorem inserted_shift (i : Fin (n + 1)) (y : Fin n → ℝ) (t : ℝ) :
    i.insertNth (α := fun _ => ℝ) (t + 1) y = i.insertNth t y + frame (n + 1) i := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [frame]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    simp [frame]

private theorem derivative_periodic
    {γ : (Fin (n + 1) → ℝ) → E}
    (hγ : ∀ (i : Fin (n + 1)) θ, γ (θ + frame (n + 1) i) = γ θ)
    (i : Fin (n + 1)) (θ : Fin (n + 1) → ℝ) :
    fderiv ℝ γ (θ + frame (n + 1) i) = fderiv ℝ γ θ := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun h => fderiv ℝ h θ) (funext (hγ i))

/-- An exact smooth form has zero period on every smooth periodic
parametrization. It suffices for the primitive to be smooth on the image. -/
theorem exact_period {γ : (Fin (n + 1) → ℝ) → E}
    (hγ : ContDiff ℝ 2 γ)
    (hPer : ∀ (i : Fin (n + 1)) θ, γ (θ + frame (n + 1) i) = γ θ)
    {η : E → E [⋀^Fin n]→L[ℝ] ℂ}
    (hη : ∀ θ, ContDiffAt ℝ 1 η (γ θ)) :
    period (fun θ => extDeriv η (γ θ) (fun i => fderiv ℝ γ θ (frame (n + 1) i))) = 0 := by
  let a := η ∘ γ
  let L := fderiv ℝ γ
  let u (θ : Fin (n + 1) → ℝ) := (a θ).compContinuousLinearMap (L θ)
  have ha : ContDiff ℝ 1 a :=
    contDiff_iff_contDiffAt.mpr (fun θ => (hη θ).comp θ (hγ.of_le (by norm_num)).contDiffAt)
  have hL : ContDiff ℝ 1 L := hγ.fderiv_right (by norm_num)
  have hu : ContDiff ℝ 1 u := ContinuousAlternatingPullbackSmooth.contDiff ha hL
  have huPer (i : Fin (n + 1)) (y : Fin n → ℝ) :
      Function.Periodic (fun t => u (i.insertNth t y)) 1 := by
    intro t
    simp only [u,a,L, Function.comp_apply, inserted_shift i y t, hPer i,
      derivative_periodic hPer i]
  have hExt (θ : Fin (n + 1) → ℝ) :
      extDeriv u θ (frame (n + 1)) =
        extDeriv η (γ θ) (fun i => fderiv ℝ γ θ (frame (n + 1) i)) := by
    have h := extDeriv_pullback ((hη θ).differentiableAt one_ne_zero) hγ.contDiffAt
      (show minSmoothness ℝ 2 ≤ 2 from by simp)
    exact congrArg (fun v => v (frame (n + 1))) h
  simpa only [hExt] using period_extDeriv hu huPer

#print axioms exact_period

end CodexAIGC.AngularPullbackPeriod