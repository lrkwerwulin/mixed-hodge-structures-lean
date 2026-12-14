import CodexAIGCAnalyticCoordinateDivision
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Topology
open Filter
namespace CodexAIGC.AnalyticCoordinateUnit
open CoordinateDivisionCoefficients
variable {d : ℕ} (i : Fin d)

theorem quotient_ne_zero {f g : E d → ℂ} (x : E d) (hxi : x i = 0)
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝 x] (fun z => z i * g z))
    (hs : Function.Surjective (fderiv ℂ f x)) : g x ≠ 0 := by
  intro hzero
  have hder : fderiv ℂ f x = 0 := by
    rw [he.fderiv_eq]
    have hc : DifferentiableAt ℂ (fun z : E d => z i) x :=
      (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).differentiableAt
    rw [fderiv_fun_mul hc hg.differentiableAt]
    rw [hxi,hzero]
    apply ContinuousLinearMap.ext
    intro v
    change (0 : ℂ) * fderiv ℂ g x v + (0 : ℂ) * fderiv ℂ (fun z : E d => z i) x v = 0
    simp
  obtain ⟨v,hv⟩ := hs 1
  rw [hder] at hv
  exact zero_ne_one hv

theorem exists_unit {f : E d → ℂ} (x : E d) (hxi : x i = 0)
    (hf : AnalyticAt ℂ f x)
    (hv : ∀ᶠ z in 𝓝 x, z i = 0 → f z = 0)
    (hs : Function.Surjective (fderiv ℂ f x)) :
    ∃ g : E d → ℂ, AnalyticAt ℂ g x ∧ g x ≠ 0 ∧
      f =ᶠ[𝓝 x] (fun z => z i * g z) := by
  obtain ⟨g,hg,he⟩ := AnalyticCoordinateDivision.on_coordinate_hyperplane i x hxi hf hv
  exact ⟨g,hg,quotient_ne_zero i x hxi hf hg he hs,he⟩

end CodexAIGC.AnalyticCoordinateUnit
