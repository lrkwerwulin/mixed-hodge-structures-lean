import CodexAIGCHolomorphicChartRealization
import CodexAIGCSimplePoleFixedChartProbe

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Filter TopologicalSpace
open scoped Topology

namespace CodexAIGC.SimplePoleGerm
open MixedHodge.PetersSteenbrink.Ch04
attribute [local instance] Classical.propDecidable

theorem of_germs {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (h : ∀ x ∈ V, ∃ c : AdaptedChart D.component x, ∃ B : Coordinates X → Alt X p,
      AnalyticAt ℂ B (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), localEquation c z ≠ 0 →
        B z = localEquation c z • a.val c.chart z) :
    HasSimplePole D V p a := by
  intro x hx
  obtain ⟨c, B, hB, hBa⟩ := h x hx
  have he := hB.eventually_analyticAt.and hBa
  obtain ⟨W, hW, hWopen, hxW⟩ := mem_nhds_iff.mp he
  let U : Opens X.space :=
    ⟨c.chart.val.source ∩ c.chart.val ⁻¹' W, c.chart.val.isOpen_inter_preimage hWopen⟩
  have hxU : x ∈ U := ⟨c.contains, hxW⟩
  let r : AdaptedChart D.component x :=
    { chart := RestrictedAnalyticChart.chart c.chart U
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains, hxU⟩
      branches := c.branches
      branches_le := c.branches_le
      label := c.label
      component_equation := by
        intro j y hy
        rw [RestrictedAnalyticChart.source] at hy
        exact c.component_equation j y hy.1 }
  let O : Opens X.space := V ⊓ ⟨r.chart.val.source, r.chart.val.open_source⟩
  have hOc : (O : Set X.space) ⊆ c.chart.val.source := by
    intro y hy
    have hyr : y ∈ r.chart.val.source := hy.2
    change y ∈ (RestrictedAnalyticChart.chart c.chart U).val.source at hyr
    rw [RestrictedAnalyticChart.source] at hyr
    exact hyr.1
  have hW_of_domain {z : Coordinates X} (hz : z ∈ chartDomain X O c.chart) : z ∈ W := by
    have hyr : c.chart.val.symm z ∈ r.chart.val.source := (interior_subset hz.2).2
    change c.chart.val.symm z ∈ (RestrictedAnalyticChart.chart c.chart U).val.source at hyr
    rw [RestrictedAnalyticChart.source] at hyr
    have hmem := hyr.2.2
    change c.chart.val (c.chart.val.symm z) ∈ W at hmem
    rwa [c.chart.val.right_inv hz.1] at hmem
  have hBO : AnalyticOnNhd ℂ B (chartDomain X O c.chart) :=
    fun z hz => (hW (hW_of_domain hz)).1
  let b := HolomorphicChartRealization.form c.chart hOc B hBO
  refine ⟨r, b, ?_⟩
  intro z hz
  let y := r.chart.val.symm z
  have hyr : y ∈ r.chart.val.source := r.chart.val.map_target hz.1
  have hyc : y ∈ c.chart.val.source := by
    change y ∈ (RestrictedAnalyticChart.chart c.chart U).val.source at hyr
    rw [RestrictedAnalyticChart.source] at hyr
    exact hyr.1
  have hyb : y ∈ interior (O : Set X.space) := interior_mono Set.inter_subset_left hz.2
  have hya : y ∈ interior ((V : Set X.space) ∩ D.openComplement) := by
    apply interior_mono _ hz.2
    exact fun _ hy => ⟨hy.1.1, hy.2⟩
  have hzc : c.chart.val y = z := r.chart.val.right_inv hz.1
  have hzO : z ∈ chartDomain X O c.chart := by
    refine ⟨hzc ▸ c.chart.val.map_source hyc, ?_⟩
    change c.chart.val.symm z ∈ interior (O : Set X.space)
    rw [← hzc, c.chart.val.left_inv hyc]
    exact hyb
  have hn : localEquation c z ≠ 0 :=
    (SimplePoleFixedChartProbe.equation_ne_iff D c z hzO.1).2 (interior_subset hya).2
  have hEq : b.val c.chart z = localEquation c z • a.val c.chart z :=
    (HolomorphicChartRealization.value c.chart hOc B hBO z hzO).trans
      ((hW (hW_of_domain hzO)).2 hn)
  have heq := HolomorphicLocalScalarProduct.scalar_eq_in_chart b a c.chart r.chart y
    hyb hya hyc hyr (localEquation c z) (by rwa [hzc])
  change b.val r.chart (r.chart.val y) = localEquation c z • a.val r.chart (r.chart.val y) at heq
  rw [r.chart.val.right_inv hz.1] at heq
  exact heq

end CodexAIGC.SimplePoleGerm

#print axioms CodexAIGC.SimplePoleGerm.of_germs
