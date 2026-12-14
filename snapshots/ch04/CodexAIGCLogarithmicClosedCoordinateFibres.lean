import CodexAIGCLogarithmicClosedCoordinateHomotopy
import CodexAIGCPuncturedDiscEulerFibre

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace CodexAIGC.LogarithmicClosedCoordinateFibres

open CoordinateDivisionCoefficients (E)
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
  LogarithmicFrameSplitDifferential PuncturedDiscDescent PuncturedDiscEulerOperator
  RegularEulerPrimitive

variable {d p : ℕ} {r : ℝ} {P : Set (E d)} {U : Set (E (d+1))} {z₀ : ℂ}

/-- The actual coefficients in the logarithmic frame are constant when
only the specified coordinate is changed within the domain. -/
def Independent (K : Finset (Fin (d+1))) (U : Set (E (d+1)))
    (j : Fin (d+1)) (a : E (d+1) → Form (d+1) p) : Prop :=
  ∀ z ∈ U, ∀ w ∈ U, (∀ k, k ≠ j → z k = w k) →
    ∀ L : Fin p → Fin (d+1), coefficient K a L z = coefficient K a L w

private theorem tuples_agree (i : Fin (d+1)) (K : Finset (Fin (d+1)))
    (a : E (d+1) → Form (d+1) (p+1)) (z w : E (d+1))
    (hN : ∀ L : Fin p → Fin (d+1), coefficient K a (Fin.cons i L) z =
      coefficient K a (Fin.cons i L) w)
    (hT : ∀ L : Fin (p+1) → Fin d, coefficient K a (i.succAbove ∘ L) z =
      coefficient K a (i.succAbove ∘ L) w) :
    ∀ J : Fin (p+1) → Fin (d+1), coefficient K a J z = coefficient K a J w := by
  classical
  intro J
  by_cases h : i ∈ Set.range J
  · obtain ⟨j,hj⟩ := h
    let σ : Equiv.Perm (Fin (p+1)) := Equiv.swap j 0
    let L := Fin.tail (J ∘ σ)
    have h₀ : (J ∘ σ) 0 = i := by
      simpa only [Function.comp_apply,σ,Equiv.swap_apply_right] using hj
    have hJ : Fin.cons (α := fun _ => Fin (d+1)) i L = J ∘ σ := by
      rw [← h₀]
      exact Fin.cons_self_tail (J ∘ σ)
    have hPerm (x : E (d+1)) :
        coefficient K a J x = Equiv.Perm.sign σ • coefficient K a (J ∘ σ) x :=
      (a x).toAlternatingMap.map_congr_perm (fun k => frame K (J k) x) σ
    rw [hPerm z, hPerm w, ← hJ, hN L]
  · have h' (j : Fin (p+1)) : ∃ k : Fin d, i.succAbove k = J j :=
      Fin.exists_succAbove_eq (fun e => h ⟨j,e⟩)
    choose L hL using h'
    have hJ : i.succAbove ∘ L = J := funext hL
    simpa only [hJ] using hT L

set_option maxHeartbeats 1500000 in
/-- Normalization along a punctured direction preserves all coordinate
independence already attained in the closed representative. -/
theorem normalize (i : Fin (d+1)) (K S : Finset (Fin (d+1))) (hi : i ∈ K)
    (hDom : ∀ z, z ∈ U ↔ split i z ∈ P ×ˢ puncturedDisc r)
    (hU : IsOpen U) (hP : IsOpen P) (hr : 0 < r) (hz₀ : z₀ ∈ puncturedDisc r)
    (hK : ∀ z ∈ U, ∀ j ∈ K, z j ≠ 0)
    (a : E (d+1) → Form (d+1) (p+1)) (ha : AnalyticOnNhd ℂ a U)
    (hClosed : EqOn (extDeriv a) 0 U) (hS : ∀ j ∈ S, Independent K U j a) :
    ∃ b : E (d+1) → Form (d+1) p, AnalyticOnNhd ℂ b U ∧
      let R (z : E (d+1)) := a z - extDeriv b z
      EqOn (extDeriv R) 0 U ∧ ∀ j ∈ insert i S, Independent K U j R := by
  obtain ⟨b,hb,hD,hN,hT⟩ := LogarithmicClosedCoordinateHomotopy.normalize i K hi hDom hU hP
    hr hz₀ hK a ha hClosed
  refine ⟨b,hb,hD,?_⟩
  intro j hj z hz w hw hSame
  have hzP := ((hDom z).1 hz).1
  have hwP := ((hDom w).1 hw).1
  have same_value (L : Fin (p+1) → Fin (d+1)) (t : ℂ) (ht : t ∈ puncturedDisc r) :
      (splitCoefficient i K hDom hP a ha L).val ((split i z).1,t) =
        (splitCoefficient i K hDom hP a ha L).val ((split i w).1,t) := by
    by_cases hji : j = i
    · subst j
      have he : (split i z).1 = (split i w).1 :=
        funext (fun k => hSame _ (i.succAbove_ne k))
      rw [he]
    · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
      have hzx : (split i).symm ((split i z).1,t) ∈ U :=
        (hDom _).2 (by rw [(split i).apply_symm_apply]; exact ⟨hzP,ht⟩)
      have hwx : (split i).symm ((split i w).1,t) ∈ U :=
        (hDom _).2 (by rw [(split i).apply_symm_apply]; exact ⟨hwP,ht⟩)
      rw [splitCoefficient_value i K hDom hP a ha L (x := ((split i z).1,t)) ⟨hzP,ht⟩,
        splitCoefficient_value i K hDom hP a ha L (x := ((split i w).1,t)) ⟨hwP,ht⟩]
      refine hS j hjS _ hzx _ hwx ?_ L
      intro k hk
      simp only [RegularEulerPrimitive.split_symm_apply]
      by_cases hki : k = i
      · subst k
        simp
      · obtain ⟨k',rfl⟩ := Fin.exists_succAbove_eq hki
        simpa only [Fin.insertNth_apply_succAbove,RegularEulerPrimitive.split_apply] using hSame _ hk
  refine tuples_agree i K (fun x => a x - extDeriv b x) z w ?_ ?_
  · intro L
    let f := splitCoefficient i K hDom hP a ha (Fin.cons i L)
    have hConst := (split_fibre_congr hP hP hr hz₀ f f hzP hwP
      (same_value (Fin.cons i L))).1
    exact (hN L hz).trans (hConst.trans (hN L hw).symm)
  · intro L
    exact (hT L hz).trans ((same_value (i.succAbove ∘ L) z₀ hz₀).trans (hT L hw).symm)

#print axioms normalize

end CodexAIGC.LogarithmicClosedCoordinateFibres
