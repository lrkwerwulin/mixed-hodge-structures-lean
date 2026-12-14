import CodexAIGCLogarithmicCoordinateConeFormula
import Mathlib.Analysis.Calculus.FDeriv.Congr

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped BigOperators Topology

namespace CodexAIGC.LogarithmicFrameNormalDerivative

open CoordinateDivisionCoefficients LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula

variable {d p : ℕ}

/-- For a form whose coefficients with the distinguished direction vanish,
the normal part of its exterior derivative is precisely the normal
derivative of the tangential coefficient. -/
theorem of_vanishing_normal (K : Finset (Fin d)) (i : Fin d) {U : Set (E d)}
    (hU : IsOpen U) {a : E d → Form d p} {z : E d} (hz : z ∈ U)
    (ha : DifferentiableAt ℂ a z)
    (hvanish : ∀ (L : Fin p → Fin d), i ∈ Set.range L → EqOn (coefficient K a L) (fun _ => 0) U)
    (L : Fin p → Fin d) :
    coefficient K (extDeriv a) (Fin.cons i L) z =
      fderiv ℂ (coefficient K a L) z (frame K i z) := by
  cases p with
  | zero =>
    let J : Fin 1 → Fin d := Fin.cons i L
    have h := exterior_coefficient (d := d) (p := 0) K (ω := a) (z := z) ha J
    change coefficient K (extDeriv a) J z =
      ∑ k : Fin 1, ((-1 : ℤ)^k.val) •
        fderiv ℂ (coefficient K a (k.removeNth J)) z (frame K (J k) z) at h
    have h₀ : (0 : Fin 1).removeNth J = L := Subsingleton.elim _ _
    simpa only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul, h₀, J, Fin.cons_zero] using h
  | succ p =>
    have hd (j : Fin (p+1)) :
        fderiv ℂ (coefficient K a (Fin.cons i (j.removeNth L))) z = 0 := by
      have h := hvanish (Fin.cons i (j.removeNth L)) ⟨0,Fin.cons_zero _ _⟩
      have he : coefficient K a (Fin.cons i (j.removeNth L)) =ᶠ[𝓝 z] (fun _ => 0) :=
        (hU.eventually_mem hz).mono (fun _ hw => h hw)
      rw [he.fderiv_eq]
      exact fderiv_const_apply (0 : ℂ)
    rw [exterior_cons K ha i L]
    have hsum : ∑ j : Fin (p+1), ((-1 : ℤ)^j.val) •
        fderiv ℂ (coefficient K a (Fin.cons i (j.removeNth L))) z (frame K (L j) z) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hd j, zero_apply, smul_zero]
    rw [hsum, sub_zero]

#print axioms of_vanishing_normal

end CodexAIGC.LogarithmicFrameNormalDerivative
