import CodexAIGCPuncturedPolydiskAxisFill
import Mathlib.Analysis.Calculus.DifferentialForm.Basic

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped ContDiff

namespace CodexAIGC.PuncturedPolydiskRecenter

open CoordinateDivisionCoefficients (E)
open PuncturedDiscDescent PuncturedPolydiskAxisFill

variable {d p : ℕ}

def translated (K : Finset (Fin (d+1))) (c : E (d+1)) (r : ℝ) : Set (E (d+1)) :=
  univ.pi (fun i => if i ∈ K then ball (c i) r \ {0} else ball (c i) r)

/-- Translation by the chart center carries the centered model used for
the analytic argument to the actual adapted coordinate neighborhood. -/
theorem translated_iff (K : Finset (Fin (d+1))) (c : E (d+1))
    (hc : ∀ i ∈ K, c i = 0) (r : ℝ) (w : E (d+1)) :
    w+c ∈ translated K c r ↔ w ∈ domain (fun _ => ball (0 : ℂ) r) r K := by
  change (∀ i ∈ (univ : Set (Fin (d+1))),
      w i + c i ∈ (if i ∈ K then ball (c i) r \ {0} else ball (c i) r)) ↔
    ∀ i ∈ (univ : Set (Fin (d+1))), w i ∈ (if i ∈ K then puncturedDisc r else ball (0 : ℂ) r)
  apply forall₂_congr
  intro i _
  by_cases hi : i ∈ K
  · simp only [if_pos hi,hc i hi,add_zero,Set.mem_sdiff,mem_ball,dist_zero_right,
      Set.mem_singleton_iff,puncturedDisc,mem_setOf_eq]
    exact and_comm
  · simp [if_neg hi,mem_ball,dist_eq_norm]

/-- Exterior differentiation commutes with the affine recentering, in real
or complex coordinates, with the same alternating tangent coordinates. -/
theorem exterior_translate {𝕜 V F : Type} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (a : V → V [⋀^Fin p]→L[𝕜] F) (c z : V) :
    extDeriv (fun w => a (w+c)) z = extDeriv a (z+c) := by
  unfold extDeriv
  rw [show fderiv 𝕜 (fun w => a (w+c)) z = fderiv 𝕜 a (z+c) from
    fderiv_comp_add_right c]

#print axioms translated_iff
#print axioms exterior_translate

end CodexAIGC.PuncturedPolydiskRecenter
