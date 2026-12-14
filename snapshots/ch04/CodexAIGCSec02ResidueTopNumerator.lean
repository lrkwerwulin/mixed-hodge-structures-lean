import CodexAIGCLogarithmicNormalExpansion
import CodexAIGCCoordinatePoleIdentity

noncomputable section
set_option autoImplicit false

open scoped BigOperators

namespace CodexAIGC.Sec02ResidueTopNumerator

open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
open CoordinatePoleIdentity LogarithmicFactorDerivative LogarithmicNormalNumerator LogarithmicNormalTuple

variable {d q m : ℕ} {ι : Type} [Fintype ι]

/-- The analytic numerator of the top-weight sum after multiplying by
the product of the ambient branch coordinates. -/
def numerator (B : Finset (Fin d)) (N : ι → Fin m → Fin d)
    (a : ι → E d → Form d q) (z : E d) : Form d (q + m) :=
  ∑ i : ι, product (B \ coordinateSet (N i)) z • appendRegular (a i z) m (N i)

theorem numerator_eq_on_complement (B : Finset (Fin d)) (N : ι → Fin m → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hB : ∀ i, coordinateSet (N i) ⊆ B)
    (a : ι → E d → Form d q) (z : E d) (hz : ∀ j ∈ B, z j ≠ 0) :
    numerator B N a z = product B z • LogarithmicNormalExpansion.sum N a z := by
  rw [numerator, LogarithmicNormalExpansion.sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (clear_within (a i) z m (N i) (hN i) B (hB i)
    (fun j => hz (N i j) (hB i (Finset.mem_image_of_mem (N i) (Finset.mem_univ j))))).symm

set_option maxHeartbeats 450000 in
theorem analytic_numerator (B : Finset (Fin d)) (N : ι → Fin m → Fin d)
    (a : ι → E d → Form d q) {z : E d} (ha : ∀ i, AnalyticAt ℂ (a i) z) :
    AnalyticAt ℂ (numerator B N a) z := by
  have hregular (i : ι) : ∀ (n : ℕ) (J : Fin n → Fin d),
      AnalyticAt ℂ (fun w => appendRegular (a i w) n J) z := by
    intro n
    induction n with
    | zero => intro J; exact ha i
    | succ n ih =>
      intro J
      let b (w : E d) := appendRegular (a i w) n (Fin.init J)
      let v := RightWedgeAlternatize.one (ContinuousLinearMap.proj (J (Fin.last n)) : E d →L[ℂ] ℂ)
      exact (ComplexAlternatingWedge.analyticAt _ _ (b z, v)).comp₂
        (ih (Fin.init J)) analyticAt_const
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (product_analytic (B \ coordinateSet (N i)) z).smul (hregular i m (N i))

set_option maxHeartbeats 520000 in
/-- On the zero face indexed by a summand, evaluating on the tangent
tuple and its ordered normal vectors extracts that summand's coefficient
times the product of the other branch coordinates. -/
theorem numerator_evaluate_on_face (B : Finset (Fin d)) (N : ι → Fin m → Fin d)
    (hN : ∀ i, Function.Injective (N i)) (hB : ∀ i, coordinateSet (N i) ⊆ B)
    (hdist : Function.Injective (fun i => coordinateSet (N i)))
    (a : ι → E d → Form d q) (k : ι) (z : E d)
    (hz : ∀ j ∈ coordinateSet (N k), z j = 0)
    (v : Fin q → E d) (hv : ∀ i j, v i (N k j) = 0) :
    numerator B N a z (extendTuple v m (N k)) =
      product (B \ coordinateSet (N k)) z * a k z v := by
  classical
  rw [numerator, ContinuousAlternatingMap.sum_apply, Finset.sum_eq_single k]
  · rw [ContinuousAlternatingMap.smul_apply, regular_evaluate _ v m (N k) (hN k) hv, smul_eq_mul]
  · intro j _ hj
    have hcard (i : ι) : (coordinateSet (N i)).card = m := by
      change (Finset.univ.image (N i)).card = m
      rw [Finset.card_image_of_injective _ (hN i), Finset.card_univ, Fintype.card_fin]
    have hnot : ¬ coordinateSet (N k) ⊆ coordinateSet (N j) := by
      intro h
      exact hj (hdist (Finset.eq_of_subset_of_card_le h (by simp only [hcard, le_refl])).symm)
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hnot
    have hprod : product (B \ coordinateSet (N j)) z = 0 :=
      Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hB k hi, hi'⟩) (hz i hi)
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hprod, zero_mul]
  · intro h
    exact (h (Finset.mem_univ k)).elim

#print axioms numerator_eq_on_complement
#print axioms analytic_numerator
#print axioms numerator_evaluate_on_face

end CodexAIGC.Sec02ResidueTopNumerator
