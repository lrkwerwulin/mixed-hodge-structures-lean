import CodexAIGCPuncturedPolydiskLogRetraction

noncomputable section
set_option autoImplicit false

open Metric Set
open scoped BigOperators

namespace CodexAIGC.PuncturedPolydiskAngularInvariance

open CoordinateDivisionCoefficients (E)
open PuncturedPolydiskExponential PuncturedPolydiskLogRetraction

variable {d : ℕ} (K : Finset (Fin (d+1)))

private def angle (w : E (d+1)) (i : Fin (d+1)) : ℝ :=
  (w i).im / (2 * Real.pi)

theorem projection_sum (w : E (d+1)) :
    projection K w = ∑ i ∈ K, angle w i • axis i := by
  funext j
  rw [projection_apply]
  simp only [Finset.sum_apply,Pi.smul_apply]
  by_cases hj : j ∈ K
  · rw [if_pos hj, Finset.sum_eq_single_of_mem j hj (fun i hi hne => by
      simp [axis,Ne.symm hne])]
    have hd : 2 * Real.pi ≠ 0 := by positivity
    have ht : angle w j * (2 * Real.pi) = (w j).im := by
      exact div_mul_cancel₀ _ hd
    apply Complex.ext
    · simp [axis,Complex.mul_re,Complex.smul_re]
    · simpa [axis,Complex.mul_im,Complex.smul_im] using ht.symm
  · rw [if_neg hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hne : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [axis,hne]

/-- An angular-invariant coefficient function takes the same value at all
points of the real affine slice chosen by the explicit retraction. -/
theorem retract_value {F : Type} {A : Fin (d+1) → Set ℂ} {r : ℝ}
    (hA : ∀ i ∉ K, A i = ball (0 : ℂ) r) (hr : 0 < r)
    (a : E (d+1) → F)
    (hInv : ∀ i ∈ K, ∀ x ∈ plane K A r, ∀ t : ℝ, a (x+t • axis i) = a x)
    (w : E (d+1)) : a (retract K r w) = a (center K r) := by
  classical
  have hCenter : center K r ∈ plane K A r := by
    have h := retract_mem K hA hr 0
    simpa [retract] using h
  have hAdd (J : Finset (Fin (d+1))) (hJK : J ⊆ K) (x : E (d+1))
      (hx : x ∈ plane K A r) :
      a (x + ∑ j ∈ J, angle w j • axis j) = a x := by
    induction J using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i J hi ih =>
      have hiK : i ∈ K := hJK (Finset.mem_insert_self i J)
      have hJS : J ⊆ K := fun _ hj => hJK (Finset.mem_insert_of_mem hj)
      have hMem := translate_mem K hx hiK (angle w i)
      rw [Finset.sum_insert hi, ← add_assoc, ih hJS _ hMem]
      exact hInv i hiK x hx (angle w i)
  rw [retract, projection_sum, add_comm]
  exact hAdd K Subset.rfl _ hCenter

#print axioms projection_sum
#print axioms retract_value

end CodexAIGC.PuncturedPolydiskAngularInvariance
