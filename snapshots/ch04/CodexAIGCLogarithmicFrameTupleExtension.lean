import CodexAIGCLogarithmicCoordinateConeFormula

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.LogarithmicFrameTupleExtension

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula

variable {d p : ℕ}

private theorem permute (K : Finset (Fin d)) (a : E d → Form d p)
    (J : Fin p → Fin d) (σ : Equiv.Perm (Fin p)) (z : E d) :
    coefficient K a J z = ((Equiv.Perm.sign σ : ℤ) : ℂ) * coefficient K a (J ∘ σ) z := by
  have h := (a z).toAlternatingMap.map_congr_perm (fun j => frame K (J j) z) σ
  change coefficient K a J z = Equiv.Perm.sign σ • coefficient K a (J ∘ σ) z at h
  simpa only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul] using h

/-- Extending normal-first and tangential coefficients extends every
coefficient of the actual alternating form. -/
theorem extends_coefficients (i : Fin (d+1)) (K : Finset (Fin (d+1)))
    (a : E (d+1) → Form (d+1) (p+1)) {U V : Set (E (d+1))}
    (hNormal : ∀ L : Fin p → Fin (d+1), ∃ g : E (d+1) → ℂ, AnalyticOnNhd ℂ g V ∧
      EqOn (coefficient K a (Fin.cons i L)) g U)
    (hTangent : ∀ L : Fin (p+1) → Fin d, ∃ g : E (d+1) → ℂ, AnalyticOnNhd ℂ g V ∧
      EqOn (coefficient K a (i.succAbove ∘ L)) g U) :
    ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ, AnalyticOnNhd ℂ g V ∧
      EqOn (coefficient K a J) g U := by
  classical
  intro J
  by_cases h : i ∈ Set.range J
  · obtain ⟨j,hj⟩ := h
    let σ : Equiv.Perm (Fin (p+1)) := Equiv.swap j 0
    let L := Fin.tail (J ∘ σ)
    have h₀ : (J ∘ σ) 0 = i := by
      simpa only [Function.comp_apply,σ,Equiv.swap_apply_right] using hj
    have hJ : Fin.cons (α := fun _ => Fin (d+1)) i L = J ∘ σ := by
      rw [← h₀]
      exact Fin.cons_self_tail (J ∘ σ)
    obtain ⟨g,hg,he⟩ := hNormal L
    rw [hJ] at he
    let s : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
    let G (z : E (d+1)) := s * g z
    refine ⟨G,fun z hz => analyticAt_const.mul (hg z hz),?_⟩
    intro z hz
    change coefficient K a J z = s * g z
    rw [← he hz]
    exact permute K a J σ z
  · have h' (j : Fin (p+1)) : ∃ k : Fin d, i.succAbove k = J j :=
      Fin.exists_succAbove_eq (fun e => h ⟨j,e⟩)
    choose L hL using h'
    have hJ : i.succAbove ∘ L = J := funext hL
    simpa only [hJ] using hTangent L

#print axioms extends_coefficients

end CodexAIGC.LogarithmicFrameTupleExtension
