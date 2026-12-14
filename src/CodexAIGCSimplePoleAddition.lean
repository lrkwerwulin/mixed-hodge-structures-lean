import CodexAIGCPetersSteenbrinkCh04Sec01Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open TopologicalSpace Filter
open scoped Topology
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.SimplePoleAddition
open MixedHodge.PetersSteenbrink.Ch04

theorem add {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Set X.space) (k : ℕ) (a b : HolomorphicForm X (V ∩ D.openComplement) k)
    (ha : HasSimplePole D V k a) (hb : HasSimplePole D V k b) :
    HasSimplePole D V k (a+b) := by
  intro x hx
  obtain ⟨c,ac,hac⟩ := ha x hx
  obtain ⟨d,bd,hbd⟩ := hb x hx
  obtain ⟨q,hq,hqn,hqe⟩ := ChartEquationRatio.exists_ratio c.chart d.chart
    (fun j => Fin.castLE c.branches_le j) (fun j => Fin.castLE d.branches_le j)
    c.label d.label D.component x c.contains d.contains
    (fun j y hy => c.component_equation j y hy)
    (fun j y hy => d.component_equation j y hy)
  have hloc : ∀ᶠ y in nhds x, y ∈ c.chart.val.source ∧ y ∈ d.chart.val.source ∧
      AnalyticAt ℂ q (c.chart.val y) ∧
      localEquation c (c.chart.val y) = q (c.chart.val y) * localEquation d (d.chart.val y) := by
    have hcont := (c.chart.val.continuousAt c.contains).tendsto
    filter_upwards [c.chart.val.open_source.mem_nhds c.contains,
      d.chart.val.open_source.mem_nhds d.contains,
      hcont.eventually (hq.eventually_analyticAt.and hqe)] with y hyc hyd hyq
    refine ⟨hyc,hyd,hyq.1,?_⟩
    simpa only [localEquation,c.chart.val.left_inv hyc] using hyq.2
  obtain ⟨O,hO,ho,hxo⟩ := eventually_nhds_iff.mp hloc
  let o : Opens X.space := ⟨O,ho⟩
  let e : AdaptedChart D.component x :=
    { chart := RestrictedAnalyticChart.chart c.chart o
      contains := by rw [RestrictedAnalyticChart.source]; exact ⟨c.contains,hxo⟩
      branches := c.branches
      branches_le := c.branches_le
      label := c.label
      component_equation := by
        intro j y hy
        rw [RestrictedAnalyticChart.source] at hy
        exact c.component_equation j y hy.1 }
  have hec : e.chart.val.source ⊆ c.chart.val.source := by
    intro y hy
    change y ∈ (RestrictedAnalyticChart.chart c.chart o).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy.1
  have heo : e.chart.val.source ⊆ O := by
    intro y hy
    change y ∈ (RestrictedAnalyticChart.chart c.chart o).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy.2
  have hed : e.chart.val.source ⊆ d.chart.val.source := fun y hy => (hO y (heo hy)).2.1
  let W : Set X.space := V ∩ e.chart.val.source
  have hWc : W ⊆ V ∩ c.chart.val.source := fun y hy => ⟨hy.1,hec hy.2⟩
  have hWd : W ⊆ V ∩ d.chart.val.source := fun y hy => ⟨hy.1,hed hy.2⟩
  let a' := formRestrict X hWc k ac
  let b' := formRestrict X hWd k bd
  have hWsource : W ⊆ c.chart.val.source := fun y hy => hec hy.2
  have hqa : ∀ y ∈ interior W, AnalyticAt ℂ q (c.chart.val y) := by
    intro y hy
    exact (hO y (heo (interior_subset hy).2)).2.2.1
  let bq := HolomorphicLocalScalarProduct.form c.chart hWsource q hqa b'
  refine ⟨e,a'+bq,?_⟩
  intro z hz
  let y := e.chart.val.symm z
  have hys : y ∈ e.chart.val.source := e.chart.val.map_target hz.1
  have hyc : y ∈ c.chart.val.source := hec hys
  have hyd : y ∈ d.chart.val.source := hed hys
  have hyv : y ∈ interior V :=
    interior_mono (show V ∩ e.chart.val.source ∩ D.openComplement ⊆ V from
      fun _ h => h.1.1) hz.2
  have hycomp : y ∈ D.openComplement := (interior_subset hz.2).2
  have hyA : y ∈ interior (V ∩ D.openComplement) := by
    rw [interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyv,hycomp⟩
  have hyC : y ∈ interior (V ∩ c.chart.val.source) := by
    rw [interior_inter,c.chart.val.open_source.interior_eq]
    exact ⟨hyv,hyc⟩
  have hyD : y ∈ interior (V ∩ d.chart.val.source) := by
    rw [interior_inter,d.chart.val.open_source.interior_eq]
    exact ⟨hyv,hyd⟩
  have hzC : c.chart.val y ∈ chartDomain X (V ∩ c.chart.val.source ∩ D.openComplement) c.chart := by
    refine ⟨c.chart.val.map_source hyc,?_⟩
    change c.chart.val.symm (c.chart.val y) ∈ interior _
    rw [c.chart.val.left_inv hyc,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyC,hycomp⟩
  have hzD : d.chart.val y ∈ chartDomain X (V ∩ d.chart.val.source ∩ D.openComplement) d.chart := by
    refine ⟨d.chart.val.map_source hyd,?_⟩
    change d.chart.val.symm (d.chart.val y) ∈ interior _
    rw [d.chart.val.left_inv hyd,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyD,hycomp⟩
  have hez : e.chart.val y = z := e.chart.val.right_inv hz.1
  have hcz : c.chart.val y = z := hez
  have haeq := HolomorphicLocalScalarProduct.scalar_eq_in_chart ac a c.chart e.chart y
    hyC hyA hyc hys (localEquation c (c.chart.val y)) (hac _ hzC)
  have hbeq := HolomorphicLocalScalarProduct.scalar_eq_in_chart bd b d.chart e.chart y
    hyD hyA hyd hys (localEquation d (d.chart.val y)) (hbd _ hzD)
  rw [hez,hcz] at haeq
  rw [hez] at hbeq
  have hzW : z ∈ chartDomain X W e.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hratio := (hO y (heo hys)).2.2.2
  rw [hcz] at hratio
  change a'.val e.chart z + bq.val e.chart z =
    localEquation e z • (a.val e.chart z + b.val e.chart z)
  rw [HolomorphicLocalScalarProduct.formula c.chart hWsource q hqa b' e.chart z hzW]
  change (if z ∈ chartDomain X W e.chart then ac.val e.chart z else 0) +
    q (c.chart.val y) • (if z ∈ chartDomain X W e.chart then bd.val e.chart z else 0) = _
  rw [if_pos hzW,if_pos hzW,hcz,haeq,hbeq]
  change localEquation c z • a.val e.chart z +
    q z • (localEquation d (d.chart.val y) • b.val e.chart z) =
    localEquation c z • (a.val e.chart z + b.val e.chart z)
  apply ContinuousAlternatingMap.ext
  intro v
  change localEquation c z * a.val e.chart z v +
    q z * (localEquation d (d.chart.val y) * b.val e.chart z v) =
    localEquation c z * (a.val e.chart z v + b.val e.chart z v)
  rw [hratio]
  ring

end CodexAIGC.SimplePoleAddition
