import CodexAIGCLogarithmicCoordinateConeFormula
import CodexAIGCLogarithmicFrameDetermination

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace CodexAIGC.LogarithmicFrameCoefficientExpansion

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame
  LogarithmicCoordinateConeFormula LogarithmicFrameDetermination
open AlternatingCoordinateExpansion (SortedIndex sorted_expansion)

variable {d p : ℕ}

/-- An arbitrary tuple coefficient is a fixed linear combination of the
sorted coefficients. Its determinant weights are independent of the point. -/
theorem expansion (K : Finset (Fin d)) (a : E d → Form d p)
    (z : E d) (hz : ∀ i ∈ K, z i ≠ 0) (L : Fin p → Fin d) :
    coefficient K a L z =
      ∑ J : SortedIndex d p, coefficient K a J.val z *
        Matrix.det (fun i j => normal (L j) (J.val i)) := by
  let M := (frameChange K z hz).toContinuousLinearEquiv.toContinuousLinearMap
  let b := (a z).compContinuousLinearMap M
  have hchange (i : Fin d) : M (normal i) = frame K i z :=
    frameChange_normal K z hz i
  have he := sorted_expansion b.toAlternatingMap (fun j => normal (L j))
  change b (fun j => normal (L j)) =
      ∑ J : SortedIndex d p, b (fun j => normal (J.val j)) *
        Matrix.det (fun i j => normal (L j) (J.val i)) at he
  have h (T : Fin p → Fin d) : b (fun j => normal (T j)) = coefficient K a T z := by
    change (a z) (fun j => M (normal (T j))) = (a z) (fun j => frame K (T j) z)
    exact congrArg (a z) (funext (fun j => hchange (T j)))
  rw [h] at he
  simpa only [h] using he

/-- Repeated coordinate directions give zero in the actual alternating form. -/
theorem eq_zero_of_not_injective (K : Finset (Fin d)) (a : E d → Form d p)
    (L : Fin p → Fin d) (hL : ¬Function.Injective L) (z : E d) :
    coefficient K a L z = 0 := by
  apply (a z).map_eq_zero_of_not_injective
  intro h
  apply hL
  intro i j hij
  exact h (congrArg (fun k => frame K k z) hij)

#print axioms expansion
#print axioms eq_zero_of_not_injective

end CodexAIGC.LogarithmicFrameCoefficientExpansion
