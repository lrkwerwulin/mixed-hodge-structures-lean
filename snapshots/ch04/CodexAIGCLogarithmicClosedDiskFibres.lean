import CodexAIGCLogarithmicClosedDiskHomotopy
import CodexAIGCLogarithmicClosedCoordinateFibres

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicClosedDiskFibres

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  RegularEulerPrimitive LogarithmicClosedCoordinateFibres

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {a c : ℂ}
  (i : Fin (d+1)) (K : Finset (Fin (d+1)))
  (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ ball a r) (hP : IsOpen P)

private theorem freeze_eq (z : E (d+1)) :
    (split i).symm ((split i z).1,c) = Function.update z i c := by
  ext j
  by_cases h : j = i
  · subst j
    simp [split_symm_apply]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp [split_symm_apply,split_apply]

include hDom hP in
set_option maxHeartbeats 1400000 in
/-- In every frame coefficient the new representative either has no
component in the integrated coordinate or is the old coefficient on the slice. -/
theorem normalize (hi : i ∉ K) (hU : IsOpen U) (hc : c ∈ ball a r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (η : E (d+1) → Form (d+1) (p+1)) (hη : AnalyticOnNhd ℂ η U)
    (hClosed : EqOn (extDeriv η) 0 U) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
      let B (z : E (d+1)) := η z - extDeriv b z
      EqOn (extDeriv B) 0 U ∧ ∀ L : Fin (p+1) → Fin (d+1),
        EqOn (coefficient K B L)
          (fun z => if i ∈ range L then 0 else coefficient K η L (Function.update z i c)) U := by
  classical
  obtain ⟨b,hb,hD,hN,hT⟩ := LogarithmicClosedDiskHomotopy.normalize i K hDom hP hi hU hc hK η hη hClosed
  let B (z : E (d+1)) := η z - extDeriv b z
  refine ⟨b,hb,hD,?_⟩
  intro J z hz
  by_cases h : i ∈ range J
  · obtain ⟨j,hj⟩ := h
    let σ : Equiv.Perm (Fin (p+1)) := Equiv.swap j 0
    let L := Fin.tail (J ∘ σ)
    have h₀ : (J ∘ σ) 0 = i := by
      simpa only [Function.comp_apply,σ,Equiv.swap_apply_right] using hj
    have hJ : Fin.cons (α := fun _ => Fin (d+1)) i L = J ∘ σ := by
      rw [← h₀]
      exact Fin.cons_self_tail (J ∘ σ)
    have hPerm : coefficient K B J z = Equiv.Perm.sign σ • coefficient K B (J ∘ σ) z :=
      (B z).toAlternatingMap.map_congr_perm (fun k => frame K (J k) z) σ
    change coefficient K B J z = _
    rw [hPerm, ← hJ, hN L hz, smul_zero]
    exact (if_pos (show i ∈ range J from ⟨j,hj⟩)).symm
  · have h' (j : Fin (p+1)) : ∃ k : Fin d, i.succAbove k = J j :=
      Fin.exists_succAbove_eq (fun he => h ⟨j,he⟩)
    choose L hL using h'
    have hJ : i.succAbove ∘ L = J := funext hL
    have hSlice : ((split i z).1,c) ∈ P ×ˢ ball a r := ⟨((hDom z).1 hz).1,hc⟩
    change coefficient K B J z = _
    simp only [if_neg h]
    calc
      coefficient K B J z = coefficient K B (i.succAbove ∘ L) z := by rw [hJ]
      _ = (LogarithmicFrameDiskIntegral.splitCoefficient i K hDom hP η hη (i.succAbove ∘ L)).val
            ((split i z).1,c) := hT L hz
      _ = coefficient K η J (Function.update z i c) := by
        rw [LogarithmicFrameDiskIntegral.splitCoefficient_value i K hDom hP η hη _ hSlice, hJ,
          freeze_eq i]

#print axioms normalize

end CodexAIGC.LogarithmicClosedDiskFibres