import CodexAIGCHolomorphicChartForms
import CodexAIGCRestrictedAnalyticChart
import CodexAIGCCh04Sec01StatementsBase

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter TopologicalSpace
open scoped Topology

namespace CodexAIGC.SimplePoleFromNumerators

open MixedHodge.PetersSteenbrink.Ch04 ChartDomainFromOpen

/-- Holomorphic extensions of the coordinate numerators near each point
give the original simple-pole condition. -/
theorem simplePole {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (a : HolomorphicForm X (V ⊓ D.openComplement) p)
    (h : ∀ x ∈ V, ∃ c : AdaptedChart D.component x, ∃ B : Coordinates X → Alt X p,
      AnalyticAt ℂ B (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), z ∈ chartDomain X (V ⊓ D.openComplement) c.chart →
        B z = localEquation c z • a.val c.chart z) :
    HasSimplePole D V p a := by
  intro x hx
  obtain ⟨c, B, hB, he⟩ := h x hx
  have hc : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ B (c.chart.val y) ∧
      (c.chart.val y ∈ chartDomain X (V ⊓ D.openComplement) c.chart →
        B (c.chart.val y) = localEquation c (c.chart.val y) • a.val c.chart (c.chart.val y)) :=
    (c.chart.val.continuousAt c.contains).tendsto.eventually (hB.eventually_analyticAt.and he)
  obtain ⟨T, hT, hTo, hxT⟩ := eventually_nhds_iff.mp hc
  let O : Opens X.space := ⟨T, hTo⟩
  let e : AdaptedChart D.component x :=
    { chart := RestrictedAnalyticChart.chart c.chart O
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains, hxT⟩
      branches := c.branches
      branches_le := c.branches_le
      label := c.label
      component_equation := by
        intro i y hy
        rw [RestrictedAnalyticChart.source] at hy
        exact c.component_equation i y hy.1 }
  let W : Opens X.space :=
    ⟨(V : Set X.space) ∩ e.chart.val.source, V.isOpen.inter e.chart.val.open_source⟩
  have hW : (W : Set X.space) ⊆ e.chart.val.source := fun _ hy => hy.2
  have hsource (y : X.space) (hy : y ∈ e.chart.val.source) :
      y ∈ c.chart.val.source ∧ y ∈ T := by
    change y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy
  have hBA : AnalyticOnNhd ℂ B (chartDomain X W e.chart) := by
    intro z hz
    let y := e.chart.val.symm z
    have hy := e.chart.val.map_target hz.1
    have hae := (hT y (hsource y hy).2).1
    have hc' : c.chart.val y = z := e.chart.val.right_inv hz.1
    rw [hc'] at hae
    exact hae
  refine ⟨e, HolomorphicChartForms.form e.chart W hW B hBA, ?_⟩
  intro z hz
  have hzW : z ∈ chartDomain X W e.chart := ⟨hz.1, interior_mono Set.inter_subset_left hz.2⟩
  rw [HolomorphicChartForms.form_at e.chart W hW B hBA z hzW]
  let y := e.chart.val.symm z
  have hye : y ∈ e.chart.val.source := e.chart.val.map_target hz.1
  have hyc := (hsource y hye).1
  have hyV : y ∈ V ⊓ D.openComplement :=
    ⟨(interior_subset hz.2).1.1, (interior_subset hz.2).2⟩
  have hzC := coordinate_mem c.chart (V ⊓ D.openComplement) ⟨y, hyV⟩ hyc
  have hez : e.chart.val y = z := e.chart.val.right_inv hz.1
  have hcz : c.chart.val y = z := hez
  have H := (hT y (hsource y hye).2).2 hzC
  have hyA : y ∈ interior ((V ⊓ D.openComplement : Opens X.space) : Set X.space) :=
    (V ⊓ D.openComplement).isOpen.interior_eq.symm ▸ hyV
  have hraw : a.val e.chart (e.chart.val y) = a.val c.chart (c.chart.val y) := by
    apply ContinuousAlternatingMap.ext
    intro v
    have hcompat := a.property.1.2 e.chart c.chart y hyA hye hyc v
    have htransition : (fun z => c.chart.val (e.chart.val.symm z)) =ᶠ[𝓝 (e.chart.val y)] id := by
      filter_upwards [e.chart.val.open_target.mem_nhds (e.chart.val.map_source hye)] with w hw
      exact e.chart.val.right_inv hw
    rw [htransition.fderiv_eq, fderiv_id] at hcompat
    exact hcompat
  rw [hez, hcz] at hraw
  rw [hcz] at H
  rw [hraw]
  exact H

#print axioms simplePole

end CodexAIGC.SimplePoleFromNumerators
