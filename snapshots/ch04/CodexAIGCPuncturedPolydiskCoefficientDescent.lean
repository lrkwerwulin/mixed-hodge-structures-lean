import CodexAIGCLogarithmicClosedCoordinateFibres
import CodexAIGCPuncturedPolydiskAxisFill

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.PuncturedPolydiskCoefficientDescent

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  PuncturedDiscDescent PuncturedPolydiskAxisFill LogarithmicClosedCoordinateFibres

variable {d p : ℕ} (A : Fin (d+1) → Set ℂ) (r : ℝ)
  (K : Finset (Fin (d+1))) (a : E (d+1) → Form (d+1) p)

/-- Independence in the given coordinates gives equality when all those
coordinates are changed within the same product domain. -/
theorem coefficients_eq (S : Finset (Fin (d+1)))
    (hS : ∀ j ∈ S, Independent K (domain A r K) j a)
    (z w : E (d+1)) (hz : z ∈ domain A r K) (hw : w ∈ domain A r K)
    (hOutside : ∀ j ∉ S, z j = w j) (L : Fin p → Fin (d+1)) :
    coefficient K a L z = coefficient K a L w := by
  classical
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have he : z = w := funext (fun j => hOutside j (by simp))
    exact congrArg (coefficient K a L) he
  | @insert i S hi ih =>
    let u := Function.update z i (w i)
    have hu : u ∈ domain A r K := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simpa only [u, Function.update_self] using hw i hj
      · simpa only [u, Function.update_of_ne hji] using hz j hj
    have h1 (j : Fin (d+1)) (hji : j ≠ i) : z j = u j := by
      simp only [u, Function.update_of_ne hji]
    have h2 (j : Fin (d+1)) (hj : j ∉ S) : u j = w j := by
      by_cases hji : j = i
      · subst j
        simp only [u,Function.update_self]
      · rw [show u j = z j from Function.update_of_ne hji _ _]
        exact hOutside j (by simp only [Finset.mem_insert, not_or]; exact ⟨hji,hj⟩)
    exact (hS i (Finset.mem_insert_self _ _) z hz u hu h1 L).trans
      (ih (fun j hj => hS j (Finset.mem_insert_of_mem hj)) u hu h2)

/-- The actual logarithmic coefficients can be evaluated on a single slice
chosen by fixing the punctured coordinates to their common base point. -/
theorem restrict_to_slice {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    (hK : ∀ j ∈ K, Independent K (domain A r K) j a)
    (L : Fin p → Fin (d+1)) :
    EqOn (coefficient K a L)
      (fun z => coefficient K a L (fun j => if j ∈ K then z₀ else z j))
      (domain A r K) := by
  intro z hz
  let w (j : Fin (d+1)) : ℂ := if j ∈ K then z₀ else z j
  have hw : w ∈ domain A r K := by
    intro j hj
    change w j ∈ (if j ∈ K then puncturedDisc r else A j)
    by_cases h : j ∈ K
    · simpa only [w,if_pos h] using hz₀
    · have hv : z j ∈ (if j ∈ K then puncturedDisc r else A j) := hz j hj
      simpa only [w,if_neg h] using hv
  exact coefficients_eq A r K a K hK z w hz hw (fun j h => by simp only [w,if_neg h]) L

#print axioms coefficients_eq
#print axioms restrict_to_slice

end CodexAIGC.PuncturedPolydiskCoefficientDescent
