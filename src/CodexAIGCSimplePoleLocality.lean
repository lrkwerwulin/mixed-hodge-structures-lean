import CodexAIGCPetersSteenbrinkCh04Sec01Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.SimplePoleLocality
open MixedHodge.PetersSteenbrink.Ch04

theorem domain_eq {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    {U V W : Set X.space} (h : V = W) (hV : V ⊆ U) (hW : W ⊆ U)
    (p : ℕ) (a : HolomorphicForm X (U ∩ D.openComplement) p) :
    HasSimplePole D V p (formRestrict X (Set.inter_subset_inter_left _ hV) p a) ↔
      HasSimplePole D W p (formRestrict X (Set.inter_subset_inter_left _ hW) p a) := by
  subst W
  rfl

theorem of_local {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (V : Opens X.space) (p : ℕ) (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) p)
    (ha : ∀ x ∈ V, ∃ O : Opens X.space, x ∈ O ∧
      HasSimplePole D (V ⊓ O : Opens X.space) p
        (formRestrict X (Set.inter_subset_inter_left _ (show ((V ⊓ O : Opens X.space) : Set X.space) ⊆ V from
          Set.inter_subset_left)) p a)) : HasSimplePole D V p a := by
  intro x hx
  obtain ⟨O,hxo,hO⟩ := ha x hx
  obtain ⟨c,b,hb⟩ := hO x ⟨hx,hxo⟩
  let e : AdaptedChart D.component x :=
    { chart := RestrictedAnalyticChart.chart c.chart O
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
    change y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy.1
  have heo : e.chart.val.source ⊆ O := by
    intro y hy
    change y ∈ (RestrictedAnalyticChart.chart c.chart O).val.source at hy
    rw [RestrictedAnalyticChart.source] at hy
    exact hy.2
  have hsub : (V : Set X.space) ∩ e.chart.val.source ⊆
      ((V ⊓ O : Opens X.space) : Set X.space) ∩ c.chart.val.source :=
    fun y hy => ⟨⟨hy.1,heo hy.2⟩,hec hy.2⟩
  refine ⟨e,formRestrict X hsub p b,?_⟩
  intro z hz
  let y := e.chart.val.symm z
  have hye : y ∈ e.chart.val.source := e.chart.val.map_target hz.1
  have hyc : y ∈ c.chart.val.source := hec hye
  have hyv : y ∈ V := (interior_subset hz.2).1.1
  have hyo : y ∈ O := heo hye
  have hyd : y ∈ D.openComplement := (interior_subset hz.2).2
  have hyb : y ∈ interior (((V ⊓ O : Opens X.space) : Set X.space) ∩ c.chart.val.source) := by
    rw [interior_inter,(V ⊓ O).isOpen.interior_eq,c.chart.val.open_source.interior_eq]
    exact ⟨⟨hyv,hyo⟩,hyc⟩
  have hya : y ∈ interior (((V ⊓ O : Opens X.space) : Set X.space) ∩ D.openComplement) := by
    rw [interior_inter,(V ⊓ O).isOpen.interior_eq,D.openComplement.isOpen.interior_eq]
    exact ⟨⟨hyv,hyo⟩,hyd⟩
  have hzc : c.chart.val y ∈ chartDomain X
      (((V ⊓ O : Opens X.space) : Set X.space) ∩ c.chart.val.source ∩ D.openComplement) c.chart := by
    refine ⟨c.chart.val.map_source hyc,?_⟩
    change c.chart.val.symm (c.chart.val y) ∈ interior _
    rw [c.chart.val.left_inv hyc,interior_inter,D.openComplement.isOpen.interior_eq]
    exact ⟨hyb,hyd⟩
  have hh := HolomorphicLocalScalarProduct.scalar_eq_in_chart b
    (formRestrict X (Set.inter_subset_inter_left _ (show ((V ⊓ O : Opens X.space) : Set X.space) ⊆ V from
      Set.inter_subset_left)) p a) c.chart e.chart y hyb hya hyc hye
      (localEquation c (c.chart.val y)) (hb _ hzc)
  have hez : e.chart.val y = z := e.chart.val.right_inv hz.1
  have hcz : c.chart.val y = z := hez
  rw [hez,hcz] at hh
  have hzB : z ∈ chartDomain X ((V : Set X.space) ∩ e.chart.val.source) e.chart :=
    ⟨hz.1,interior_mono Set.inter_subset_left hz.2⟩
  have hzA : z ∈ chartDomain X (((V ⊓ O : Opens X.space) : Set X.space) ∩ D.openComplement) e.chart :=
    ⟨hz.1,hya⟩
  change (if z ∈ chartDomain X ((V : Set X.space) ∩ e.chart.val.source) e.chart then b.val e.chart z else 0) =
    localEquation e z • a.val e.chart z
  rw [if_pos hzB,hh]
  change localEquation c z •
    (if z ∈ chartDomain X (((V ⊓ O : Opens X.space) : Set X.space) ∩ D.openComplement) e.chart
      then a.val e.chart z else 0) = localEquation e z • a.val e.chart z
  rw [if_pos hzA]
  rfl

end CodexAIGC.SimplePoleLocality
