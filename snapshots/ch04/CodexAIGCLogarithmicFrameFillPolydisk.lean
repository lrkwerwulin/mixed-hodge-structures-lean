import CodexAIGCLogarithmicFrameFillCoordinate
import CodexAIGCPuncturedPolydiskAxisFill
import CodexAIGCLogarithmicPrimitiveDerivative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Metric Set

namespace CodexAIGC.LogarithmicFrameFillPolydisk

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula LogarithmicFrameSplitDifferential
  PuncturedDiscDescent PuncturedPolydiskAxisFill RegularEulerPrimitive

variable {d p : ℕ}

set_option maxHeartbeats 1800000 in
/-- The coefficient extensions can be filled successively while all
primitives stay on the original punctured domain. -/
theorem fill (A : Fin (d+1) → Set ℂ) (hA : ∀ j, IsOpen (A j))
    {r : ℝ} (hr : 0 < r) {z₀ : ℂ} (hz₀ : z₀ ∈ puncturedDisc r)
    (K : Finset (Fin (d+1))) (hK : ∀ j ∈ K, A j = ball (0 : ℂ) r)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a (domain A r K))
    (hDerivative : ∀ J : Fin (p+2) → Fin (d+1), ∃ g : E (d+1) → ℂ,
      AnalyticOnNhd ℂ g (univ.pi A) ∧ EqOn (coefficient K (extDeriv a) J) g (domain A r K)) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b (domain A r K) ∧
      ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ,
        AnalyticOnNhd ℂ g (univ.pi A) ∧
          EqOn (coefficient K (fun z => a z - extDeriv b z) J) g (domain A r K) := by
  let U := domain A r K
  have hopen : IsOpen U := isOpen_domain A r hA K
  have hnonzero (z : E (d+1)) (hz : z ∈ U) (i : Fin (d+1)) (hi : i ∈ K) : z i ≠ 0 :=
    PuncturedPolydiskAxisFill.nonzero A r K hz hi
  have fill_remaining (S : Finset (Fin (d+1))) (hSK : S ⊆ K)
      (b₀ : E (d+1) → Form (d+1) p) (hb₀ : AnalyticOnNhd ℂ b₀ U)
      (hCo : ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ,
        AnalyticOnNhd ℂ g (domain A r S) ∧
          EqOn (coefficient K (fun z => a z - extDeriv b₀ z) J) g U) :
      ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
        ∀ J : Fin (p+1) → Fin (d+1), ∃ g : E (d+1) → ℂ, AnalyticOnNhd ℂ g (univ.pi A) ∧
          EqOn (coefficient K (fun z => a z - extDeriv b z) J) g U := by
    induction S using Finset.induction_on generalizing b₀ with
    | empty =>
      exact ⟨b₀,hb₀,fun J => by simpa only [domain_empty] using hCo J⟩
    | @insert i S hi ih =>
      have hiS : i ∈ insert i S := Finset.mem_insert_self _ _
      have hiK : i ∈ K := hSK hiS
      have hSK' : S ⊆ K := fun _ h => hSK (Finset.mem_insert_of_mem h)
      have hDom := mem_split_punctured A r i K hiK
      have hDomHalf := mem_split_punctured A r i (insert i S) hiS
      have hDomFull (z : E (d+1)) :
          z ∈ domain A r S ↔ split i z ∈ parameters A r i (insert i S) ×ˢ ball (0 : ℂ) r := by
        simpa only [Finset.erase_insert hi] using mem_split_filled A r i (insert i S) (hK i hiK) z
      have hP := isOpen_parameters A r hA i K
      have hQ := isOpen_parameters A r hA i (insert i S)
      have hPQ := parameters_subset A r i hSK hK
      let a₁ (z : E (d+1)) := a z - extDeriv b₀ z
      have hDa := exterior_analytic hb₀
      have ha₁ : AnalyticOnNhd ℂ a₁ U := fun z hz => (ha z hz).sub (hDa z hz)
      have hD₁ (z : E (d+1)) (hz : z ∈ U) : extDeriv a₁ z = extDeriv a z :=
        LogarithmicPrimitiveDerivative.derivative_subtract (ha z hz) (hb₀ z hz)
      have hReg (J : Fin (p+2) → Fin (d+1)) : ∃ g : E (d+1) → ℂ,
          AnalyticOnNhd ℂ g (domain A r S) ∧ EqOn (coefficient K (extDeriv a₁) J) g U := by
        obtain ⟨g,hg,hgVal⟩ := hDerivative J
        have hsub : domain A r S ⊆ univ.pi A := by
          rw [← domain_empty A r]
          exact domain_subset A r (Finset.empty_subset S) (fun j hj => hK j (hSK' hj))
        refine ⟨g,hg.mono hsub,?_⟩
        intro z hz
        change extDeriv a₁ z (fun j => frame K (J j) z) = g z
        rw [hD₁ z hz]
        exact hgVal hz
      obtain ⟨b,hb,hNew⟩ := LogarithmicFrameFillCoordinate.fill i K hiK hDom hDomHalf hDomFull
        hopen hP hQ hPQ hr hz₀ hnonzero a₁ ha₁ hCo hReg
      let B := b₀ + b
      have hB : AnalyticOnNhd ℂ B U := fun z hz => (hb₀ z hz).add (hb z hz)
      apply ih hSK' B hB
      intro J
      obtain ⟨g,hg,hgVal⟩ := hNew J
      refine ⟨g,hg,?_⟩
      intro z hz
      have he : a z - extDeriv B z = a₁ z - extDeriv b z := by
        change a z - extDeriv (b₀+b) z = (a z - extDeriv b₀ z) - extDeriv b z
        rw [extDeriv_add (hb₀ z hz).differentiableAt (hb z hz).differentiableAt, sub_sub]
      change (a z - extDeriv B z) (fun j => frame K (J j) z) = g z
      rw [he]
      exact hgVal hz
  have hzero : extDeriv (0 : E (d+1) → Form (d+1) p) = 0 :=
    LogarithmicPrimitiveDerivative.derivative_zero
  apply fill_remaining K (Subset.rfl : K ⊆ K) 0 (fun _ _ => analyticAt_const)
  intro J
  refine ⟨coefficient K a J,fun z hz => coefficient_analytic K (ha z hz) J,?_⟩
  intro z _
  change (a z - extDeriv (0 : E (d+1) → Form (d+1) p) z) (fun j => frame K (J j) z) =
    a z (fun j => frame K (J j) z)
  rw [hzero]
  simp only [Pi.zero_apply,sub_zero]

#print axioms fill

/-- The previous coordinate law on the original adapted ball. -/
theorem on_ball {n : ℕ} (c : E n) (K : Finset (Fin n)) (hK : ∀ j ∈ K, c j = 0)
    {r : ℝ} (hr : 0 < r) (a : E n → Form n (p+1))
    (ha : AnalyticOnNhd ℂ a (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0}))
    (hDerivative : ∀ J : Fin (p+2) → Fin n, ∃ g : E n → ℂ, AnalyticOnNhd ℂ g (ball c r) ∧
      EqOn (coefficient K (extDeriv a) J) g (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0})) :
    ∃ b : E n → Form n p, AnalyticOnNhd ℂ b (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0}) ∧
      ∀ J : Fin (p+1) → Fin n, ∃ g : E n → ℂ, AnalyticOnNhd ℂ g (ball c r) ∧
        EqOn (coefficient K (fun z => a z - extDeriv b z) J) g
          (ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0}) := by
  cases n with
  | zero =>
    have hS : {z : E 0 | ∀ i ∈ K, z i ≠ 0} = univ :=
      eq_univ_of_forall (fun _ i => Fin.elim0 i)
    have hzero : extDeriv (0 : E 0 → Form 0 p) = 0 :=
      LogarithmicPrimitiveDerivative.derivative_zero
    rw [hS,inter_univ] at ha ⊢
    refine ⟨0,fun _ _ => analyticAt_const,?_⟩
    intro J
    refine ⟨coefficient K a J,fun z hz => coefficient_analytic K (ha z hz) J,?_⟩
    intro z _
    change (a z - extDeriv (0 : E 0 → Form 0 p) z) (fun j => frame K (J j) z) =
      a z (fun j => frame K (J j) z)
    rw [hzero]
    simp only [Pi.zero_apply,sub_zero]
  | succ d =>
    let A (j : Fin (d+1)) := ball (c j) r
    have hA (j : Fin (d+1)) : IsOpen (A j) := isOpen_ball
    have hAi (j : Fin (d+1)) (hj : j ∈ K) : A j = ball (0 : ℂ) r := by
      change ball (c j) r = ball (0 : ℂ) r
      rw [hK j hj]
    have hB : ball c r = univ.pi A := ball_pi _ hr
    have hU : domain A r K = ball c r ∩ {z | ∀ i ∈ K, z i ≠ 0} := by
      rw [hB]
      ext z
      constructor
      · intro hz
        refine ⟨?_,fun i hi => PuncturedPolydiskAxisFill.nonzero A r K hz hi⟩
        have h := domain_subset A r (Finset.empty_subset K) hAi hz
        rwa [domain_empty] at h
      · rintro ⟨hball,hn⟩ j hj
        change z j ∈ (if j ∈ K then puncturedDisc r else A j)
        by_cases hmem : j ∈ K
        · rw [if_pos hmem]
          have hw : z j ∈ ball (0 : ℂ) r := (hAi j hmem) ▸ hball j hj
          exact ⟨hn j hmem,by simpa only [mem_ball,dist_zero_right] using hw⟩
        · rw [if_neg hmem]
          exact hball j hj
    let z₀ : ℂ := (r/2 : ℝ)
    have hz₀ : z₀ ∈ puncturedDisc r := by
      refine ⟨Complex.ofReal_ne_zero.mpr (by linarith),?_⟩
      change ‖((r/2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    rw [← hU] at ha
    rw [← hU,hB] at hDerivative ⊢
    exact fill A hA hr hz₀ K hAi a ha hDerivative

#print axioms on_ball

end CodexAIGC.LogarithmicFrameFillPolydisk
