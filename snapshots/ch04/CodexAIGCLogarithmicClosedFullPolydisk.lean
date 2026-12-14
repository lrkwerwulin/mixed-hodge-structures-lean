import CodexAIGCLogarithmicClosedDiskFibres
import CodexAIGCLogarithmicClosedPolydiskFibres
import CodexAIGCPuncturedPolydiskCoefficientDescent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicClosedFullPolydisk

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  RegularEulerPrimitive LogarithmicClosedCoordinateFibres PuncturedDiscDescent
  LogarithmicFrameSplitDifferential
  PuncturedPolydiskAxisFill

variable {d p : ℕ} (A : Fin (d+1) → Set ℂ) {r : ℝ} (K : Finset (Fin (d+1)))

private theorem update_mem {i : Fin (d+1)} (hi : i ∉ K) (hAi : A i = ball (0 : ℂ) r)
    (hr : 0 < r) {z : E (d+1)} (hz : z ∈ domain A r K) :
    Function.update z i 0 ∈ domain A r K := by
  intro j hj
  change Function.update z i 0 j ∈ (if j ∈ K then puncturedDisc r else A j)
  by_cases hji : j = i
  · subst j
    simpa only [Function.update_self, if_neg hi, hAi, mem_ball, dist_self] using hr
  · have h := hz j hj
    change z j ∈ (if j ∈ K then puncturedDisc r else A j) at h
    simpa only [Function.update_of_ne hji] using h

set_option maxHeartbeats 2200000 in
/-- Every coefficient of a closed positive-degree form can be reduced
to a constant, and coefficients involving ordinary disk directions vanish.
The primitive is holomorphic on the same punctured polydisk. -/
theorem normalize (hA : ∀ j, IsOpen (A j)) (hr : 0 < r)
    {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    (hDisk : ∀ i ∉ K, A i = ball (0 : ℂ) r)
    (η : E (d+1) → Form (d+1) (p+1))
    (hη : AnalyticOnNhd ℂ η (domain A r K))
    (hClosed : EqOn (extDeriv η) 0 (domain A r K)) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b (domain A r K) ∧
      let R (z : E (d+1)) := η z - extDeriv b z
      (∀ L : Fin (p+1) → Fin (d+1), ∀ z ∈ domain A r K, ∀ w ∈ domain A r K,
        coefficient K R L z = coefficient K R L w) ∧
      (∀ L : Fin (p+1) → Fin (d+1), (∃ j, L j ∉ K) →
        EqOn (coefficient K R L) (fun _ => 0) (domain A r K)) := by
  classical
  let U := domain A r K
  have hU : IsOpen U := isOpen_domain A r hA K
  have hNonzero (z : E (d+1)) (hz : z ∈ U) (i : Fin (d+1)) (hi : i ∈ K) : z i ≠ 0 :=
    PuncturedPolydiskAxisFill.nonzero A r K hz hi
  let R (b : E (d+1) → Form (d+1) p) (z : E (d+1)) := η z - extDeriv b z
  have induct (S : Finset (Fin (d+1))) (hSK : Disjoint S K) :
      ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
        (∀ j ∈ K ∪ S, Independent K U j (R b)) ∧
        (∀ L : Fin (p+1) → Fin (d+1), (∃ j, L j ∈ S) →
          EqOn (coefficient K (R b) L) (fun _ => 0) U) := by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨b,hb,hInd⟩ := LogarithmicClosedPolydiskFibres.normalize A hA hr hz₀ K η hη hClosed
      refine ⟨b,hb,?_,?_⟩
      · simpa only [Finset.union_empty] using hInd
      · intro L hL
        simp at hL
    | @insert i S hiS ih =>
      have hi : i ∉ K := fun h => (Finset.disjoint_left.mp hSK) (Finset.mem_insert_self _ _) h
      have hOld : Disjoint S K := Finset.disjoint_left.mpr
        (fun _ hj => (Finset.disjoint_left.mp hSK) (Finset.mem_insert_of_mem hj))
      obtain ⟨b₀,hb₀,hInd,hVan⟩ := ih hOld
      let ω := R b₀
      have hω : AnalyticOnNhd ℂ ω U := fun z hz => (hη z hz).sub (exterior_analytic hb₀ z hz)
      have hD : EqOn (extDeriv ω) 0 U := fun z hz =>
        (LogarithmicPrimitiveDerivative.derivative_subtract (hη z hz) (hb₀ z hz)).trans (hClosed hz)
      have hDomain (z : E (d+1)) : z ∈ U ↔ split i z ∈ parameters A r i K ×ˢ ball (0 : ℂ) r := by
        simpa only [U, Finset.erase_eq_of_notMem hi] using
          mem_split_filled A r i K (hDisk i hi) z
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := by simpa only [mem_ball, dist_self] using hr
      obtain ⟨b,hb,_,hEval⟩ := LogarithmicClosedDiskFibres.normalize i K hDomain
        (isOpen_parameters A r hA i K) hi hU h0 hNonzero ω hω hD
      let B := b₀ + b
      have hValue (z : E (d+1)) (hz : z ∈ U) : R B z = ω z - extDeriv b z := by
        change η z - extDeriv (b₀ + b) z = (η z - extDeriv b₀ z) - extDeriv b z
        rw [extDeriv_add (hb₀ z hz).differentiableAt (hb z hz).differentiableAt, sub_sub]
      have hCoe (L : Fin (p+1) → Fin (d+1)) (z : E (d+1)) (hz : z ∈ U) :
          coefficient K (R B) L z =
            if i ∈ range L then 0 else coefficient K ω L (Function.update z i 0) := by
        simpa only [coefficient, hValue z hz] using hEval L hz
      refine ⟨B,fun z hz => (hb₀ z hz).add (hb z hz),?_,?_⟩
      · intro j hj z hz w hw hSame L
        rw [hCoe L z hz,hCoe L w hw]
        by_cases hL : i ∈ range L
        · simp only [if_pos hL]
        simp only [if_neg hL]
        by_cases hji : j = i
        · subst j
          have hUpdated : Function.update z i 0 = Function.update w i 0 := by
            ext k
            by_cases hki : k = i
            · subst k
              simp only [Function.update_self]
            · simp only [Function.update_of_ne hki, hSame k hki]
          rw [hUpdated]
        · have hjOld : j ∈ K ∪ S := by
            rcases Finset.mem_union.mp hj with h | h
            · exact Finset.mem_union_left _ h
            · exact Finset.mem_union_right _ ((Finset.mem_insert.mp h).resolve_left hji)
          refine hInd j hjOld _ (update_mem A K hi (hDisk i hi) hr hz)
            _ (update_mem A K hi (hDisk i hi) hr hw) ?_ L
          intro k hkj
          by_cases hki : k = i
          · subst k
            simp only [Function.update_self]
          · simpa only [Function.update_of_ne hki] using hSame k hkj
      · rintro L ⟨j,hj⟩ z hz
        rw [hCoe L z hz]
        by_cases hL : i ∈ range L
        · simp only [if_pos hL]
        · rw [if_neg hL]
          have hLS : L j ∈ S :=
            (Finset.mem_insert.mp hj).resolve_left (fun he => hL ⟨j,he⟩)
          exact hVan L ⟨j,hLS⟩ (update_mem A K hi (hDisk i hi) hr hz)
  let O : Finset (Fin (d+1)) := Finset.univ \ K
  have hOK : Disjoint O K := Finset.disjoint_left.mpr fun j hj hk =>
    (Finset.mem_sdiff.mp hj).2 hk
  obtain ⟨b,hb,hInd,hVan⟩ := induct O hOK
  refine ⟨b,hb,?_,?_⟩
  · intro L z hz w hw
    have hAll (j : Fin (d+1)) : j ∈ K ∪ O := by
      by_cases hj : j ∈ K <;> simp [O,hj]
    exact PuncturedPolydiskCoefficientDescent.coefficients_eq A r K (R b) Finset.univ
      (fun j _ => hInd j (hAll j)) z w hz hw (fun j h => (h (Finset.mem_univ j)).elim) L
  · rintro L ⟨j,hj⟩
    exact hVan L ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩⟩

#print axioms normalize

end CodexAIGC.LogarithmicClosedFullPolydisk