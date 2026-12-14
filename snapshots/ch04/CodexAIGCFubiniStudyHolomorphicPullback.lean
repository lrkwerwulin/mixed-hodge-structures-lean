import CodexAIGCVoisinCh03FubiniStudyCoordinates
import CodexAIGCAlternatingPullbackSmoothness
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff

namespace CodexAIGC.FubiniStudyHolomorphicPullback

open Voisin.Ch03

variable {m n : ℕ} {f : (Fin m → ℂ) → Fin n → ℂ} {x : Fin m → ℂ}

/-- The real coordinate pullback of the Fubini–Study form. -/
def form (f : (Fin m → ℂ) → Fin n → ℂ) (x : Fin m → ℂ) :
    (Fin m → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  (coordinateFubiniStudy (f x)).compContinuousLinearMap (fderiv ℝ f x)

theorem smoothAt (hf : AnalyticAt ℂ f x) : ContDiffAt ℝ ∞ (form f) x := by
  have hr : AnalyticAt ℝ f x := hf.restrictScalars
  have hs : ContDiffAt ℝ ∞ f x := hr.contDiffAt
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hs.fderiv_right (m := ∞) (by simp)
  have h := (ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := Fin m → ℂ) (F := Fin n → ℂ) (G := ℝ) (ι := Fin 2) ∞).comp_contDiffAt x hd
  exact h.clm_apply (coordinateFubiniStudy_contDiff.comp_contDiffAt x hs)

theorem closedAt (hf : AnalyticAt ℂ f x) : extDeriv (form f) x = 0 := by
  have hr : AnalyticAt ℝ f x := hf.restrictScalars
  have hm : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  unfold form
  rw [extDeriv_pullback
    (coordinateFubiniStudy_contDiff.differentiable (by simp) (f x))
    (hr.contDiffAt : ContDiffAt ℝ ∞ f x) hm, coordinateFubiniStudy_closed] <;> rfl

private theorem on_pair (hf : AnalyticAt ℂ f x) (u v : Fin m → ℂ) :
    form f x ![u,v] = coordinateFubiniStudy (f x) ![fderiv ℂ f x u, fderiv ℂ f x v] := by
  unfold form
  rw [hf.differentiableAt.fderiv_restrictScalars (𝕜 := ℝ)]
  change coordinateFubiniStudy (f x) (fun i => fderiv ℂ f x (![u,v] i)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem i_invariant (hf : AnalyticAt ℂ f x) (u v : Fin m → ℂ) :
    form f x ![Complex.I • u, Complex.I • v] = form f x ![u,v] := by
  rw [on_pair hf, on_pair hf, map_smul, map_smul]
  exact coordinateFubiniStudy_i_invariant (f x) (fderiv ℂ f x u) (fderiv ℂ f x v)

theorem positive (hf : AnalyticAt ℂ f x) (hinj : Function.Injective (fderiv ℂ f x))
    {v : Fin m → ℂ} (hv : v ≠ 0) : 0 < form f x ![v, Complex.I • v] := by
  rw [on_pair hf, map_smul]
  apply coordinateFubiniStudy_positive
  intro h
  apply hv
  exact hinj (h.trans (map_zero (fderiv ℂ f x)).symm)

end CodexAIGC.FubiniStudyHolomorphicPullback

#print axioms CodexAIGC.FubiniStudyHolomorphicPullback.smoothAt
#print axioms CodexAIGC.FubiniStudyHolomorphicPullback.closedAt
#print axioms CodexAIGC.FubiniStudyHolomorphicPullback.i_invariant
#print axioms CodexAIGC.FubiniStudyHolomorphicPullback.positive
