import CodexAIGCLogarithmicFrameSynthesis
import CodexAIGCLogarithmicFrameCoefficientExpansion
import CodexAIGCPuncturedDiscEulerOperator
import CodexAIGCLogarithmicFrameContraction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators Topology

namespace CodexAIGC.LogarithmicCoefficientOperator

open CoordinateDivisionCoefficients (E normal)
open LogarithmicCoordinateFrame   LogarithmicCoordinateConeFormula PuncturedDiscEulerOperator
open AlternatingCoordinateExpansion (SortedIndex)

variable {d p : ℕ} {U : Set (E d)}

def coefficientSection (K : Finset (Fin d)) (hU : IsOpen U) (a : E d → Form d p)
    (ha : AnalyticOnNhd ℂ a U) (L : Fin p → Fin d) : functions U where
  val := U.indicator (coefficient K a L)
  property := ⟨fun z hz => (coefficient_analytic K (ha z hz) L).congr
    ((hU.eventually_mem hz).mono (fun _ hw => (indicator_of_mem hw _).symm)),
    fun _ hz => indicator_of_notMem hz _⟩

theorem section_value (K : Finset (Fin d)) (hU : IsOpen U) (a : E d → Form d p)
    (ha : AnalyticOnNhd ℂ a U) (L : Fin p → Fin d) {z : E d} (hz : z ∈ U) :
    (coefficientSection K hU a ha L).val z = coefficient K a L z :=
  indicator_of_mem hz _

private def weight (L : Fin p → Fin d) (J : SortedIndex d p) : ℂ :=
  Matrix.det (fun i j => normal (L j) (J.val i))

private theorem section_expansion (K : Finset (Fin d)) (hU : IsOpen U)
    (hK : ∀ z ∈ U, ∀ i ∈ K, z i ≠ 0) (a : E d → Form d p)
    (ha : AnalyticOnNhd ℂ a U) (L : Fin p → Fin d) :
    coefficientSection K hU a ha L = ∑ J : SortedIndex d p, weight L J • coefficientSection K hU a ha J.val := by
  apply Subtype.ext
  funext z
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hz : z ∈ U
  · simp only [section_value K hU a ha _ hz]
    rw [LogarithmicFrameCoefficientExpansion.expansion K a z (hK z hz) L]
    simp only [weight, mul_comm]
  · rw [(coefficientSection K hU a ha L).property.2 z hz]
    symm
    apply Finset.sum_eq_zero
    intro J _
    rw [(coefficientSection K hU a ha J.val).property.2 z hz, mul_zero]

/-- Acting linearly on all sorted coefficients yields an analytic form and
commutes with evaluating on an arbitrary logarithmic coordinate tuple. -/
theorem acts_on_all_coefficients (K : Finset (Fin d)) (hU : IsOpen U)
    (hK : ∀ z ∈ U, ∀ i ∈ K, z i ≠ 0) (a : E d → Form d p)
    (ha : AnalyticOnNhd ℂ a U) (T : functions U →ₗ[ℂ] functions U) :
    ∃ b : E d → Form d p, AnalyticOnNhd ℂ b U ∧
      ∀ L z, z ∈ U → coefficient K b L z = (T (coefficientSection K hU a ha L)).val z := by
  let g (J : SortedIndex d p) := (T (coefficientSection K hU a ha J.val)).val
  let b := LogarithmicFrameSynthesis.form K g
  refine ⟨b,?_,?_⟩
  · intro z hz
    exact LogarithmicFrameSynthesis.analytic K (hK z hz)
      (fun J => (T (coefficientSection K hU a ha J.val)).property.1 z hz)
  · intro L z hz
    have hval (J : SortedIndex d p) : coefficient K b J.val z = g J z :=
      LogarithmicFrameSynthesis.coefficient K g z (hK z hz) J
    rw [LogarithmicFrameCoefficientExpansion.expansion K b z (hK z hz) L,
      section_expansion K hU hK a ha L, map_sum]
    change _ = (↑(∑ J : SortedIndex d p, T (weight L J • coefficientSection K hU a ha J.val)) : E d → ℂ) z
    simp only [hval, map_smul, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, g, weight, mul_comm]

/-- Integration of the first-slot contraction has no coefficient in
the selected direction. This property holds on the actual section domain. -/
theorem integrate_contraction (K : Finset (Fin d)) (i : Fin d) (hU : IsOpen U)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0) (a : E d → Form d (p+1))
    (ha : AnalyticOnNhd ℂ a U) (T : functions U →ₗ[ℂ] functions U) :
    ∃ b : E d → Form d p, AnalyticOnNhd ℂ b U ∧
      (∀ L z, z ∈ U → coefficient K b L z =
        (T (coefficientSection K hU (LogarithmicFrameContraction.contraction K i a)
          (fun w hw => LogarithmicFrameContraction.analytic K i (ha w hw)) L)).val z) ∧
      (∀ L : Fin p → Fin d, i ∈ Set.range L → EqOn (coefficient K b L) (fun _ => 0) U) := by
  let a' := LogarithmicFrameContraction.contraction K i a
  have ha' : AnalyticOnNhd ℂ a' U := fun z hz =>
    LogarithmicFrameContraction.analytic K i (ha z hz)
  obtain ⟨b,hb,hcoef⟩ := acts_on_all_coefficients K hU hK a' ha' T
  refine ⟨b,hb,hcoef,?_⟩
  intro L hL z hz
  obtain ⟨j,hj⟩ := hL
  have he : coefficientSection K hU a' ha' L = 0 := by
    apply Subtype.ext
    funext w
    change (coefficientSection K hU a' ha' L).val w = 0
    by_cases hw : w ∈ U
    · rw [section_value K hU a' ha' L hw]
      exact LogarithmicFrameContraction.repeated_coordinate K i a L w hj
    · exact (coefficientSection K hU a' ha' L).property.2 w hw
  rw [hcoef L z hz, he, map_zero]
  rfl

#print axioms acts_on_all_coefficients
#print axioms integrate_contraction

end CodexAIGC.LogarithmicCoefficientOperator
