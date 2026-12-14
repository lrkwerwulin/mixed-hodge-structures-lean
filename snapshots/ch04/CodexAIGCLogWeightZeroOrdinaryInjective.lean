import CodexAIGCLogWeightZeroSections
import CodexAIGCAnalyticCoordinateFaceDensity

noncomputable section
set_option autoImplicit false

open scoped Topology
open Filter

namespace CodexAIGC.LogWeightZeroOrdinaryInjective

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

private theorem in_complement {x y : X.space} (c : AdaptedChart D.component x)
    (hy : y ∈ c.chart.val.source) (h : ∀ i, c.chart.val y i ≠ 0) :
    y ∈ D.openComplement := by
  change y ∉ ⋃ i, D.component i
  intro hy'
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy'
  obtain ⟨r, _, hr⟩ := (c.component_equation i y hy).1 hi
  exact h _ hr

private theorem chart_eq (V : Opens X.space) (p : ℕ) {a b : HolomorphicForm X V p}
    (h : ordinaryToLogSections D V p a = ordinaryToLogSections D V p b)
    {x : X.space} (c : AdaptedChart D.component x) {z : Coordinates X}
    (hz : z ∈ chartDomain X V c.chart) : a.val c.chart z = b.val c.chart z := by
  classical
  ext v
  apply sub_eq_zero.mp
  apply AnalyticCoordinateFaceDensity.extend_zero ∅ (x := z)
    (f := fun w : Coordinates X => a.val c.chart w v - b.val c.chart w v) (by simp)
  · let L := ContinuousAlternatingMap.apply ℂ (Coordinates X) ℂ v
    have ha := (L.analyticAt (a.val c.chart z)).comp (a.property.2 c.chart z hz)
    have hb := (L.analyticAt (b.val c.chart z)).comp (b.property.2 c.chart z hz)
    exact (ha.sub hb).continuousAt
  · filter_upwards [(HolomorphicChartRealization.domain_open (V := V) c.chart).mem_nhds hz]
      with w hw hr
    let y := c.chart.val.symm w
    have hy := c.chart.val.map_target hw.1
    have hc : y ∈ D.openComplement := in_complement D c hy (by
      intro i hi
      apply hr.2 i (by simp)
      change c.chart.val (c.chart.val.symm w) i = 0 at hi
      rwa [c.chart.val.right_inv hw.1] at hi)
    have hp : w ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart := by
      refine ⟨hw.1, ?_⟩
      rw [(V.isOpen.inter D.openComplement.isOpen).interior_eq]
      exact ⟨interior_subset hw.2, hc⟩
    have he := congrArg (fun t : LogarithmicForm D V p => t.val.val c.chart w) h
    change (if w ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart then
      a.val c.chart w else 0) = (if w ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement)
        c.chart then b.val c.chart w else 0) at he
    rw [if_pos hp, if_pos hp] at he
    exact sub_eq_zero.mpr (congrArg (fun t : Alt X p => t v) he)

/-- Ordinary forms are determined by their restrictions to the complement
of the actual SNC divisor. -/
theorem injective (V : Opens X.space) (p : ℕ) :
    Function.Injective (ordinaryToLogSections D V p) := by
  intro a b h
  apply Subtype.ext
  funext e z
  by_cases hz : z ∈ chartDomain X V e
  · let y := e.val.symm z
    obtain ⟨c⟩ := D.adapted y
    have hy : y ∈ V := interior_subset hz.2
    have he : y ∈ e.val.source := e.val.map_target hz.1
    have hq := HolomorphicChartRealization.value_mem (V := V) c.chart hy c.contains
    have hcb := chart_eq D V p h c hq
    rw [← e.val.right_inv hz.1]
    ext v
    rw [a.property.1.2 e c.chart y hz.2 he c.contains v,
      b.property.1.2 e c.chart y hz.2 he c.contains v, hcb]
  · rw [a.property.1.1 e z hz, b.property.1.1 e z hz]

#print axioms injective

end CodexAIGC.LogWeightZeroOrdinaryInjective
