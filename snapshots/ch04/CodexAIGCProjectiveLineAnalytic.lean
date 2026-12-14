import CodexAIGCProjectiveLineTopology
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.ProjectiveLineCoordinates

variable {n : ℕ}

def transition (i k : Fin (n+1)) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => representative i z (k.succAbove j) / representative i z k

theorem transition_coordinates (i k : Fin (n+1)) (z : Fin n → ℂ)
    (hk : representative i z k ≠ 0) :
    transition i k z = coordinates k
      ⟨(line i z).val, representative i z, Submodule.subset_span (Set.mem_singleton _), hk⟩ := by
  funext j
  symm
  exact coordinates_ratio k _ (Submodule.subset_span (Set.mem_singleton _)) hk j

private theorem representative_analyticAt (i k : Fin (n+1)) (z : Fin n → ℂ) :
    AnalyticAt ℂ (fun w : Fin n → ℂ => representative i w k) z := by
  refine Fin.succAboveCases i ?_ (fun j => ?_) k
  · simpa only [representative_at] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : Fin n → ℂ => (1 : ℂ)) z)
  · let P : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have h : (fun w : Fin n → ℂ => representative i w (i.succAbove j)) = ⇑P := by
      funext w
      rw [representative_succAbove]
      exact (ContinuousLinearMap.proj_apply j w).symm
    rw [h]
    exact P.analyticAt z

theorem transition_analytic (i k : Fin (n+1)) :
    AnalyticOnNhd ℂ (transition i k) {z | representative i z k ≠ 0} := by
  intro z hz
  apply analyticAt_pi_iff.2
  intro j
  exact (representative_analyticAt i (k.succAbove j) z).div (representative_analyticAt i k z) hz

end CodexAIGC.ProjectiveLineCoordinates
