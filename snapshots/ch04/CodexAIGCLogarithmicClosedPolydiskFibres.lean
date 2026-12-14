import CodexAIGCLogarithmicClosedCoordinateFibres
import CodexAIGCPuncturedPolydiskAxisFill
import CodexAIGCLogarithmicPrimitiveDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicClosedPolydiskFibres

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula LogarithmicFrameSplitDifferential
  PuncturedDiscDescent PuncturedPolydiskAxisFill RegularEulerPrimitive
  LogarithmicClosedCoordinateFibres

variable {d p : ℕ}

set_option maxHeartbeats 1500000 in
/-- Every closed holomorphic form of positive degree on the punctured product
has a cohomologous representative whose logarithmic coefficients are constant
along all punctured coordinates. The primitive stays on the original domain. -/
theorem normalize (A : Fin (d+1) → Set ℂ) (hA : ∀ j, IsOpen (A j))
    {r : ℝ} (hr : 0 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    (K : Finset (Fin (d+1))) (a : E (d+1) → Form (d+1) (p+1))
    (ha : AnalyticOnNhd ℂ a (domain A r K)) (hClosed : EqOn (extDeriv a) 0 (domain A r K)) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b (domain A r K) ∧
      ∀ j ∈ K, Independent K (domain A r K) j (fun z => a z - extDeriv b z) := by
  let U := domain A r K
  have hopen : IsOpen U := isOpen_domain A r hA K
  have hnonzero (z : E (d+1)) (hz : z ∈ U) (i : Fin (d+1)) (hi : i ∈ K) : z i ≠ 0 :=
    PuncturedPolydiskAxisFill.nonzero A r K hz hi
  have induct (S : Finset (Fin (d+1))) (hSK : S ⊆ K) :
      ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
        ∀ j ∈ S, Independent K U j (fun z => a z - extDeriv b z) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0,fun _ _ => analyticAt_const,?_⟩
      intro j hj
      simp at hj
    | @insert i S hi ih =>
      have hiK : i ∈ K := hSK (Finset.mem_insert_self _ _)
      have hSK' : S ⊆ K := fun _ h => hSK (Finset.mem_insert_of_mem h)
      obtain ⟨b₀,hb₀,hPrev⟩ := ih hSK'
      let a₁ (z : E (d+1)) := a z - extDeriv b₀ z
      have hD := exterior_analytic hb₀
      have ha₁ : AnalyticOnNhd ℂ a₁ U := fun z hz => (ha z hz).sub (hD z hz)
      have hClosed₁ : EqOn (extDeriv a₁) 0 U := fun z hz =>
        (LogarithmicPrimitiveDerivative.derivative_subtract (ha z hz) (hb₀ z hz)).trans (hClosed hz)
      obtain ⟨b,hb,_,hNorm⟩ := LogarithmicClosedCoordinateFibres.normalize i K S hiK
        (mem_split_punctured A r i K hiK) hopen (isOpen_parameters A r hA i K)
        hr hz₀ hnonzero a₁ ha₁ hClosed₁ hPrev
      let B := b₀ + b
      refine ⟨B,fun z hz => (hb₀ z hz).add (hb z hz),?_⟩
      have hValue (z : E (d+1)) (hz : z ∈ U) :
          a z - extDeriv B z = a₁ z - extDeriv b z := by
        change a z - extDeriv (b₀+b) z = (a z - extDeriv b₀ z) - extDeriv b z
        rw [extDeriv_add (hb₀ z hz).differentiableAt (hb z hz).differentiableAt, sub_sub]
      intro j hj z hz w hw hSame L
      have h := hNorm j hj z hz w hw hSame L
      simpa only [coefficient,hValue z hz,hValue w hw] using h
  exact induct K (Subset.rfl : K ⊆ K)

#print axioms normalize

end CodexAIGC.LogarithmicClosedPolydiskFibres
