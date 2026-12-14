import CodexAIGCHolomorphicChartRealization
import CodexAIGCAnalyticRadialPrimitive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter Metric Set TopologicalSpace
open scoped ContDiff Topology

namespace CodexAIGC.HolomorphicLocalPoincare
open MixedHodge.PetersSteenbrink.Ch04
open HolomorphicChartRealization

private theorem translate_derivative {X : AnalyticManifold} {p : ℕ}
    (a : Coordinates X → Alt X p) (c z : Coordinates X)
    (ha : AnalyticAt ℂ a (c + z)) :
    extDeriv (fun w => a (c + w)) z = extDeriv a (c + z) := by
  have hT : AnalyticAt ℂ (fun w : Coordinates X => c + w) z :=
    analyticAt_const.add analyticAt_id
  have hd (w : Coordinates X) : fderiv ℂ (fun u : Coordinates X => c + u) w =
      ContinuousLinearMap.id ℂ (Coordinates X) :=
    (fderiv_const_add c).trans (hasFDerivAt_id w).fderiv
  have h := extDeriv_pullback (f := fun w : Coordinates X => c + w)
    ha.differentiableAt (hT.contDiffAt (n := ⊤)) le_top
  have hi {n : ℕ} (v : Alt X n) :
      v.compContinuousLinearMap (ContinuousLinearMap.id ℂ (Coordinates X)) = v := by
    ext args
    rfl
  simpa only [hd, hi] using h

theorem derivative_chart_value {X : AnalyticManifold} {V : Opens X.space} {p : ℕ}
    (a : HolomorphicForm X V p) (e : Chart X) {z : Coordinates X}
    (hz : z ∈ chartDomain X V e) :
    (formDerivative X V p a).val e z = extDeriv (a.val e) z := if_pos hz

/-- On a smaller chart neighborhood, a closed holomorphic form of positive degree is exact. -/
theorem locally_exact {X : AnalyticManifold} (V : Opens X.space) (x : X.space) (hx : x ∈ V)
    (n : ℕ) (a : HolomorphicForm X V (n+1)) (ha : formDerivative X V (n+1) a = 0) :
    ∃ (O : Opens X.space) (_ : x ∈ O) (hOV : O ≤ V) (b : HolomorphicForm X O n),
      formDerivative X O n b = formRestrict X hOV (n+1) a := by
  classical
  let e : Chart X := ⟨Classical.choose (X.covers x), (Classical.choose_spec (X.covers x)).1⟩
  have he : x ∈ e.val.source := (Classical.choose_spec (X.covers x)).2
  let c := e.val x
  let U := (fun z : Coordinates X => c + z) ⁻¹' chartDomain X V e
  have hU : IsOpen U := (domain_open (V := V) e).preimage (continuous_const.add continuous_id)
  have h0 : (0 : Coordinates X) ∈ U := by
    change c + 0 ∈ chartDomain X V e
    rw [add_zero]
    exact value_mem e hx he
  let A (z : Coordinates X) := a.val e (c + z)
  have hA : AnalyticAt ℂ A 0 :=
    (a.property.2 e _ h0).comp (analyticAt_const.add analyticAt_id)
  have hclosed (z : Coordinates X) (hz : z ∈ U) : extDeriv A z = 0 := by
    rw [show extDeriv A z = extDeriv (a.val e) (c+z) from
      translate_derivative (a.val e) c z (a.property.2 e _ hz),
      ← derivative_chart_value a e hz, ha]
    rfl
  obtain ⟨W, hW, hW0, hWU, hP, hd⟩ :=
    AnalyticRadialPrimitive.closed_at_origin hU h0 A hA hclosed
  let S := (fun z : Coordinates X => z - c) ⁻¹' W
  have hS : IsOpen S := hW.preimage (continuous_id.sub continuous_const)
  have hSdom (z : Coordinates X) (hz : z ∈ S) : z ∈ chartDomain X V e := by
    have h : c + (z - c) ∈ chartDomain X V e := hWU hz
    simpa [sub_eq_add_neg, add_left_comm, add_comm] using h
  let O : Opens X.space := ⟨e.val.source ∩ e.val ⁻¹' S, e.val.isOpen_inter_preimage hS⟩
  have hOx : x ∈ O := ⟨he, by
    change (e.val x - c) ∈ W
    rw [show e.val x = c from rfl, sub_self]
    exact hW0⟩
  have hOV : O ≤ V := by
    intro y hy
    have h := (hSdom _ hy.2).2
    change e.val.symm (e.val y) ∈ interior (V : Set X.space) at h
    rw [e.val.left_inv hy.1, V.isOpen.interior_eq] at h
    exact h
  have hOe : (O : Set X.space) ⊆ e.val.source := fun _ h => h.1
  have hOS (z : Coordinates X) (hz : z ∈ chartDomain X O e) : z ∈ S := by
    have hc := interior_subset hz.2
    have h : e.val (e.val.symm z) ∈ S := hc.2
    rwa [e.val.right_inv hz.1] at h
  let B (z : Coordinates X) := AnalyticRadialPrimitive.primitive A (z-c)
  have hB : AnalyticOnNhd ℂ B (chartDomain X O e) := by
    intro z hz
    have hT : AnalyticAt ℂ (fun w : Coordinates X => w - c) z :=
      analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (f := fun w : Coordinates X => w-c)
      (g := AnalyticRadialPrimitive.primitive A) (hP (z-c) (hOS z hz)) hT
  let b := HolomorphicChartRealization.form e hOe B hB
  refine ⟨O, hOx, hOV, b, ext_on_chart e hOe ?_⟩
  intro z hz
  rw [derivative_value e hOe B hB z hz]
  have hE : extDeriv B z = A (z-c) := by
    have hshift : extDeriv B z = extDeriv (AnalyticRadialPrimitive.primitive A) (z-c) := by
      simpa only [B, sub_eq_add_neg, add_comm] using
        (translate_derivative (AnalyticRadialPrimitive.primitive A) (-c) z
          (by simpa only [sub_eq_add_neg, add_comm] using hP _ (hOS z hz)))
    rw [hshift, hd _ (hOS z hz)]
  rw [hE]
  change a.val e (c+(z-c)) = if z ∈ chartDomain X O e then a.val e z else 0
  rw [if_pos hz]
  simp [sub_eq_add_neg, add_left_comm]

end CodexAIGC.HolomorphicLocalPoincare

#print axioms CodexAIGC.HolomorphicLocalPoincare.locally_exact
