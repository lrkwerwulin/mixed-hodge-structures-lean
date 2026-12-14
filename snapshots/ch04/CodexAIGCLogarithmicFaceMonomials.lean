import CodexAIGCAlternatingCoordinateExpansion

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.LogarithmicFaceMonomials

open AlternatingCoordinateExpansion

variable {d : ℕ} {B J K : Finset (Fin d)} {z : E d}

/-- A coordinate monomial outside a logarithmic index set vanishes on any
face containing a coordinate outside that index set. -/
theorem vanishes (hJB : J ⊆ B) (hJK : ¬ J ⊆ K) (hz : ∀ i ∈ J, z i = 0) :
    (∏ i ∈ B \ K, z i) = 0 := by
  obtain ⟨i, hi, hik⟩ : ∃ i ∈ J, i ∉ K := by
    by_contra! h
    exact hJK h
  have hm : i ∈ B \ K := Finset.mem_sdiff.2 ⟨hJB hi, hik⟩
  exact Finset.prod_eq_zero hm (hz i hi)

/-- On a face with as many indices as the weight, the coordinate
coefficient of that face is isolated from all other terms. -/
theorem on_face (A : Finset (Finset (Fin d))) (hJ : J ∈ A) (hJB : J ⊆ B)
    (hcard : ∀ K ∈ A, K.card ≤ J.card) (hz : ∀ i ∈ J, z i = 0)
    (g : Finset (Fin d) → ℂ) :
    (∑ K ∈ A, (∏ i ∈ B \ K, z i) * g K) = (∏ i ∈ B \ J, z i) * g J := by
  apply Finset.sum_eq_single_of_mem J hJ
  intro K hK hne
  have hn : ¬ J ⊆ K := fun h => hne (Finset.eq_of_subset_of_card_le h (hcard K hK)).symm
  rw [vanishes hJB hn hz, zero_mul]

/-- On a face of strictly higher weight every lower-weight coefficient
vanishes after clearing the common logarithmic denominator. -/
theorem lower_weight (A : Finset (Finset (Fin d))) (hJB : J ⊆ B)
    (hcard : ∀ K ∈ A, K.card < J.card) (hz : ∀ i ∈ J, z i = 0)
    (g : Finset (Fin d) → ℂ) :
    (∑ K ∈ A, (∏ i ∈ B \ K, z i) * g K) = 0 := by
  apply Finset.sum_eq_zero
  intro K hK
  have hn : ¬ J ⊆ K := fun h => (Nat.not_le_of_lt (hcard K hK)) (Finset.card_le_card h)
  rw [vanishes hJB hn hz, zero_mul]

#print axioms on_face
#print axioms lower_weight

end CodexAIGC.LogarithmicFaceMonomials
