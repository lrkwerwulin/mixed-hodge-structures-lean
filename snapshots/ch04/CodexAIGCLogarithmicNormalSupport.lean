import CodexAIGCLogarithmicFactorDerivative
import CodexAIGCAlternatingCoordinateWedgeCoefficient

noncomputable section
set_option autoImplicit false

namespace CodexAIGC.LogarithmicNormalSupport

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  ComplexAlternatingWedge LogarithmicFactorDerivative RightWedgeAlternatize

variable {d p : ℕ}

/-- A missing normal coordinate forces the coefficient of an appended
logarithmic form to vanish on the actual coordinate tuple. -/
theorem coefficient_zero (a : E d → Form d p) (z : E d) :
    ∀ (m : ℕ) (K : Fin m → Fin d) (J : Fin (p+m) → Fin d),
      Function.Injective J → (i : Fin m) → (∀ r, J r ≠ K i) →
      append a m K z (coordinateTuple J) = 0 := by
  intro m
  induction m with
  | zero =>
      intro K J hJ i
      exact Fin.elim0 i
  | succ m ih =>
      intro K J hJ i hi
      let j := K (Fin.last m)
      let b := append a m (Fin.init K) z
      change wedge b ((z j)⁻¹ • one (ContinuousLinearMap.proj j)) (coordinateTuple J) = 0
      rw [wedge_smul_right, ContinuousAlternatingMap.smul_apply]
      by_cases h : ∃ r, J r = j
      · obtain ⟨r, hr⟩ := h
        have hi' : i ≠ Fin.last m := fun hh => hi r (hh.symm ▸ hr)
        obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hi'
        have he : r.removeNth (coordinateTuple J) = coordinateTuple (J ∘ r.succAbove) := rfl
        have hz : b (coordinateTuple (J ∘ r.succAbove)) = 0 :=
          ih (Fin.init K) (J ∘ r.succAbove) (hJ.comp Fin.succAbove_right_injective) k
            (fun t => hi (r.succAbove t))
        rw [wedge_at b j J hJ r hr, he, hz, mul_zero, mul_zero, smul_zero]
      · have h' (r : Fin (p+m+1)) : J r ≠ j := fun hr => h ⟨r, hr⟩
        rw [wedge_zero b j J h', smul_zero]

#print axioms coefficient_zero

end CodexAIGC.LogarithmicNormalSupport
