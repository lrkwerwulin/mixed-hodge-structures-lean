import CodexAIGCSec02OrderedResidueSlice
import CodexAIGCRestrictedAnalyticChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResiduePrefixChart

open MixedHodge.PetersSteenbrink.Ch04 Sec02OrderedResidueSlice

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {x : intersectionSpace D I}

set_option maxHeartbeats 460000 in
/-- Near a clean point of the slice, the same coordinate functions define
an ordered adapted chart with only the normal branches. -/
theorem exists_prefix (c : IntersectionAdaptedChart D I x) (t : intersectionSpace D I)
    (ht : t.val ∈ c.adapted.chart.val.source) (hclean : t ∈ cleanIntersectionSet D I) :
    ∃ W : Opens X.space, t.val ∈ W ∧
      ∃ b : IntersectionAdaptedChart D I t,
        b.adapted.chart = RestrictedAnalyticChart.chart c.adapted.chart W ∧
        b.adapted.branches = I.card := by
  let e := c.adapted.chart
  have hnon (a : Fin c.adapted.branches) (ha : ¬ a.val < I.card) :
      e.val t.val (Fin.castLE c.adapted.branches_le a) ≠ 0 := by
    have hi : c.adapted.label a ∉ I := by
      intro hmem
      obtain ⟨j, hj⟩ := exists_orderedLabel_eq (D := D) (I := I) _ hmem
      have hcast : Fin.castLE c.enough j = a :=
        c.adapted.label.injective ((c.first_labels j).trans hj)
      apply ha
      rw [← hcast]
      exact j.isLt
    intro hz
    apply hclean
    exact ⟨c.adapted.label a, hi, (c.adapted.component_equation _ t.val ht).mpr ⟨a, rfl, hz⟩⟩
  have hnear (a : Fin c.adapted.branches) :
      ∀ᶠ u in 𝓝 t.val, ¬ a.val < I.card → e.val u (Fin.castLE c.adapted.branches_le a) ≠ 0 := by
    by_cases ha : a.val < I.card
    · exact Eventually.of_forall (fun _ h => (h ha).elim)
    · have hcont : ContinuousAt (fun u : X.space => e.val u (Fin.castLE c.adapted.branches_le a))
          t.val :=
        (continuous_apply _).continuousAt.comp (e.val.continuousAt ht)
      exact (hcont.eventually_ne (hnon a ha)).mono (fun _ h _ => h)
  obtain ⟨S, hS, hOpen, htS⟩ := eventually_nhds_iff.mp (Filter.eventually_all.mpr hnear)
  let W : Opens X.space := ⟨S, hOpen⟩
  let b : AdaptedChart D.component t.val :=
    { chart := RestrictedAnalyticChart.chart e W
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨ht, htS⟩
      branches := I.card
      branches_le := bound c
      label := (Fin.castLEEmb c.enough).trans c.adapted.label
      component_equation := by
        intro j u hu
        rw [RestrictedAnalyticChart.source] at hu
        change u ∈ D.component j ↔ ∃ i : Fin I.card,
          c.adapted.label (Fin.castLE c.enough i) = j ∧ e.val u (Fin.castLE (bound c) i) = 0
        rw [c.adapted.component_equation j u hu.1]
        constructor
        · rintro ⟨a, ha, hz⟩
          by_cases hk : a.val < I.card
          · exact ⟨⟨a.val, hk⟩, ha, hz⟩
          · exact (hS u hu.2 a hk hz).elim
        · rintro ⟨i, hi, hz⟩
          exact ⟨Fin.castLE c.enough i, hi, hz⟩ }
  exact ⟨W, htS, ⟨b, le_rfl, c.first_labels⟩, rfl, rfl⟩

#print axioms exists_prefix

/-- Restricting the chart domain leaves the coefficient form in the chart
unchanged on its overlap with the form domain. -/
theorem restricted_form_value {U : Set X.space} {p : ℕ} (a : HolomorphicForm X U p)
    (e : Chart X) (W : Opens X.space) (z : Coordinates X)
    (hz : z ∈ chartDomain X U (RestrictedAnalyticChart.chart e W)) :
    a.val (RestrictedAnalyticChart.chart e W) z = a.val e z := by
  let e' := RestrictedAnalyticChart.chart e W
  let t := e'.val.symm z
  have ht : t ∈ interior U := hz.2
  have he' : t ∈ e'.val.source := e'.val.map_target hz.1
  have he : t ∈ e.val.source := by
    have h := he'
    change t ∈ (RestrictedAnalyticChart.chart e W).val.source at h
    rw [RestrictedAnalyticChart.source] at h
    exact h.1
  have hz' : e'.val t = z := e'.val.right_inv hz.1
  have hz₀ : e.val t = z := hz'
  have htarget : z ∈ e.val.target := hz₀ ▸ e.val.map_source he
  have hEq : (fun w => e.val (e'.val.symm w)) =ᶠ[𝓝 z] id := by
    filter_upwards [e.val.open_target.mem_nhds htarget] with w hw
    exact e.val.right_inv hw
  have hd : fderiv ℂ (fun w => e.val (e'.val.symm w)) z =
      ContinuousLinearMap.id ℂ (Coordinates X) := by
    rw [hEq.fderiv_eq, fderiv_id]
  ext v
  have h := a.property.1.2 e' e t ht he' he v
  rw [hz', hz₀, hd] at h
  exact h

#print axioms restricted_form_value

end CodexAIGC.Sec02ResiduePrefixChart
