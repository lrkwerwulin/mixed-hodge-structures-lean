import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCHolomorphicChartOperations
import CodexAIGCDlogProductRule
import CodexAIGCChartBranchUnit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.DlogChartChange
open MixedHodge.PetersSteenbrink.Ch04
variable {X : AnalyticManifold}

theorem coordinate_value (i : Fin X.dimension) (z : Coordinates X) :
    DlogProductRule.value (fun w : Coordinates X => w i) z = dlogCoordinate X i z := by
  unfold DlogProductRule.value dlogCoordinate
  have hd : fderiv ℂ (fun w : Coordinates X => w i) z = ContinuousLinearMap.proj i :=
    (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).hasFDerivAt.fderiv
  rw [hd]
  ext v
  rfl

theorem coordinate_pullback (e f : Chart X) (i : Fin X.dimension) (z : Coordinates X)
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) :
    (dlogCoordinate X i (f.val (e.val.symm z))).compContinuousLinearMap
      (fderiv ℂ (fun w => f.val (e.val.symm w)) z) =
    DlogProductRule.value (fun w => f.val (e.val.symm w) i) z := by
  have ha := X.analytic_transition e.val e.property f.val f.property z hz
  ext v
  rw [DlogProductRule.apply_value,fderiv_apply ha.differentiableAt i]
  rfl

theorem wedge_pullback {p q : ℕ} (a : Alt X p) (b : Alt X q)
    (L : Coordinates X →L[ℂ] Coordinates X) :
    (localWedge X a b).compContinuousLinearMap L =
      localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) := by
  ext v
  change localWedge X a b (fun i => L (v i)) =
    localWedge X (a.compContinuousLinearMap L) (b.compContinuousLinearMap L) v
  rw [localWedge_apply,localWedge_apply]
  rfl

theorem branch_regular {N : ℕ} {D : Fin N → Set X.space} {x : X.space}
    (c d : AdaptedChart D x) (j : Fin d.branches) :
    ∃ O : Opens X.space, x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      (O : Set X.space) ⊆ d.chart.val.source ∧
      ∃ b : HolomorphicForm X O 1, ∃ k : Option (Fin c.branches),
        ∀ z ∈ chartDomain X O c.chart,
          (∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0) →
          (dlogCoordinate X (Fin.castLE d.branches_le j)
            (d.chart.val (c.chart.val.symm z))).compContinuousLinearMap
            (fderiv ℂ (fun w => d.chart.val (c.chart.val.symm w)) z) =
          match k with
          | none => b.val c.chart z
          | some i => dlogCoordinate X (Fin.castLE c.branches_le i) z + b.val c.chart z := by
  let q := fun z : Coordinates X => d.chart.val (c.chart.val.symm z) (Fin.castLE d.branches_le j)
  have hz0 : c.chart.val x ∈ c.chart.val.target ∩ c.chart.val.symm ⁻¹' d.chart.val.source := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ d.chart.val.source
    rw [c.chart.val.left_inv c.contains]
    exact d.contains
  have hq0 : AnalyticAt ℂ q (c.chart.val x) :=
    ChartEquationRatio.component_analytic c.chart d.chart
      (fun i => Fin.castLE d.branches_le i) _ hz0 j
  by_cases hj : d.chart.val x (Fin.castLE d.branches_le j) = 0
  · obtain ⟨i,hij,hi,u,hu,hun,hue⟩ := ChartBranchUnit.exists_unit c.chart d.chart
      (fun i => Fin.castLE c.branches_le i) (fun i => Fin.castLE d.branches_le i)
      c.label d.label D x c.contains d.contains c.component_equation d.component_equation j hj
    have hloc : ∀ᶠ y in nhds x,
        y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
          AnalyticAt ℂ u (c.chart.val y) ∧ u (c.chart.val y) ≠ 0 ∧
            q =ᶠ[nhds (c.chart.val y)] (fun z => z (Fin.castLE c.branches_le i) * u z) := by
      have hc := (c.chart.val.continuousAt c.contains).tendsto
      filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
        d.chart.val.open_source.mem_nhds d.contains,
        hc.eventually (hu.eventually_analyticAt.and
          ((hu.continuousAt.eventually_ne hun).and hue.eventuallyEq_nhds))] with y hyc hyd hy
      exact ⟨hyc,hyd,hy.1,hy.2.1,hy.2.2⟩
    obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hloc
    let O : Opens X.space := ⟨U,ho⟩
    have hc : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => (hU y hy).1
    have hd : (O : Set X.space) ⊆ d.chart.val.source := fun y hy => (hU y hy).2.1
    have hau : ∀ y ∈ interior (O : Set X.space), AnalyticAt ℂ u (c.chart.val y) :=
      fun y hy => (hU y (interior_subset hy)).2.2.1
    have hnu : ∀ y ∈ interior (O : Set X.space), u (c.chart.val y) ≠ 0 :=
      fun y hy => (hU y (interior_subset hy)).2.2.2.1
    refine ⟨O,hx,hc,hd,HolomorphicChartOperations.dlog c.chart hc u hau hnu,some i,?_⟩
    intro z hz hn
    have hy : c.chart.val.symm z ∈ O := interior_subset hz.2
    have he := (hU _ hy).2.2.2.2
    have hu' : AnalyticAt ℂ u z := by
      simpa only [c.chart.val.right_inv hz.1] using hau _ hz.2
    have hn' : u z ≠ 0 := by
      simpa only [c.chart.val.right_inv hz.1] using hnu _ hz.2
    have he' : q =ᶠ[nhds z] (fun w => w (Fin.castLE c.branches_le i) * u w) := by
      simpa only [c.chart.val.right_inv hz.1] using he
    rw [coordinate_pullback c.chart d.chart _ z ⟨hz.1,hd hy⟩,
      DlogProductRule.congr he',DlogProductRule.mul (fun w : Coordinates X => w (Fin.castLE c.branches_le i)) u z
        (ContinuousLinearMap.proj _ : Coordinates X →L[ℂ] ℂ).differentiableAt
        hu'.differentiableAt (hn i) hn',coordinate_value,
      HolomorphicChartOperations.dlog_formula _ _ _ _ _ z hz]
    rfl
  · have hqn : q (c.chart.val x) ≠ 0 := by
      dsimp only [q]
      rw [c.chart.val.left_inv c.contains]
      exact hj
    have hloc : ∀ᶠ y in nhds x,
        y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
          AnalyticAt ℂ q (c.chart.val y) ∧ q (c.chart.val y) ≠ 0 := by
      have hc := (c.chart.val.continuousAt c.contains).tendsto
      filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
        d.chart.val.open_source.mem_nhds d.contains,
        hc.eventually (hq0.eventually_analyticAt.and (hq0.continuousAt.eventually_ne hqn))] with y hyc hyd hy
      exact ⟨hyc,hyd,hy.1,hy.2⟩
    obtain ⟨U,hU,ho,hx⟩ := eventually_nhds_iff.mp hloc
    let O : Opens X.space := ⟨U,ho⟩
    have hc : (O : Set X.space) ⊆ c.chart.val.source := fun y hy => (hU y hy).1
    have hd : (O : Set X.space) ⊆ d.chart.val.source := fun y hy => (hU y hy).2.1
    have haq : ∀ y ∈ interior (O : Set X.space), AnalyticAt ℂ q (c.chart.val y) :=
      fun y hy => (hU y (interior_subset hy)).2.2.1
    have hnq : ∀ y ∈ interior (O : Set X.space), q (c.chart.val y) ≠ 0 :=
      fun y hy => (hU y (interior_subset hy)).2.2.2
    refine ⟨O,hx,hc,hd,HolomorphicChartOperations.dlog c.chart hc q haq hnq,none,?_⟩
    intro z hz hn
    rw [coordinate_pullback c.chart d.chart _ z ⟨hz.1,hd (interior_subset hz.2)⟩,
      HolomorphicChartOperations.dlog_formula _ _ _ _ _ z hz]
    rfl

end CodexAIGC.DlogChartChange
