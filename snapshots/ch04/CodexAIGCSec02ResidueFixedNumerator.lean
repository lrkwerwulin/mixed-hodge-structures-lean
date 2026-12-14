import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCSimplePoleFixedChartProbe
import CodexAIGCHolomorphicChartForms

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.Sec02ResidueFixedNumerator

open MixedHodge.PetersSteenbrink.Ch04 Sec02PointwiseResidueLaw
open SimplePoleFixedChartProbe

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}

private theorem ordered_equation {x : intersectionSpace D I}
    (c : IntersectionAdaptedChart D I x) (hc : c.adapted.branches = I.card) (z : Coordinates X) :
    localEquation c.adapted z =
      ∏ i : Fin I.card, z (Fin.castLE (le_trans c.enough c.adapted.branches_le) i) := by
  unfold localEquation
  refine Fintype.prod_equiv (finCongr hc) _ _ (fun i => ?_)
  exact congrArg z (Fin.ext rfl)

set_option maxHeartbeats 520000 in
/-- The holomorphic numerator can be taken in any prescribed ordered chart
having exactly the normal branches. -/
theorem exists_at_chart (a : LogarithmicForm D V (I.card + q))
    (y : (intersectionModel D I).analytic.space) (hy : (intersectionModel D I).map y ∈ V)
    (c : IntersectionAdaptedChart D I ((intersectionModel D I).underlying y))
    (hc : c.adapted.branches = I.card) :
    ∃ b : LocalNumerator D I q V a y, b.chart = c := by
  let x := (intersectionModel D I).map y
  let e := c.adapted.chart
  have hxs : x ∈ e.val.source := c.adapted.contains
  obtain ⟨B, hB, hEq⟩ := extension D V (I.card + q) a.val a.property.1 x hy c.adapted
  have hnear : ∀ᶠ t in 𝓝 x, t ∈ V ∧ t ∈ e.val.source ∧
      AnalyticAt ℂ B (e.val t) ∧ (localEquation c.adapted (e.val t) ≠ 0 →
        B (e.val t) = localEquation c.adapted (e.val t) • a.val.val e (e.val t)) := by
    have he := (e.val.continuousAt hxs).tendsto
    filter_upwards [V.isOpen.mem_nhds hy, e.val.open_source.mem_nhds hxs,
      he.eventually hB.eventually_analyticAt, he.eventually hEq] with t htV htE htB htEq
    exact ⟨htV, htE, htB, htEq⟩
  obtain ⟨S, hS, hOpen, hxS⟩ := eventually_nhds_iff.mp hnear
  let W : Opens X.space := ⟨S, hOpen⟩
  have hWV : W ≤ V := fun t ht => (hS t ht).1
  have hWE : (W : Set X.space) ⊆ e.val.source := fun t ht => (hS t ht).2.1
  have hBW : AnalyticOnNhd ℂ B (chartDomain X W e) :=
    fun z hz => by
      have h := (hS _ (interior_subset hz.2)).2.2.1
      rwa [e.val.right_inv hz.1] at h
  let N := HolomorphicChartForms.form e W hWE B hBW
  refine ⟨⟨c, hc, W, hWV, hxS, hWE, N, ?_⟩, rfl⟩
  intro z hz
  have hzW : z ∈ chartDomain X W e := ⟨hz.1, interior_mono inter_subset_left hz.2⟩
  have ht : e.val.symm z ∈ (W ⊓ D.openComplement : Opens X.space) := interior_subset hz.2
  have hn : localEquation c.adapted z ≠ 0 := (equation_ne_iff D c.adapted z hz.1).2 ht.2
  have h := (hS _ ht.1).2.2.2
  rw [e.val.right_inv hz.1] at h
  change N.val e z = _
  rw [HolomorphicChartForms.form_at e W hWE B hBW z hzW, h hn, ordered_equation c hc]

#print axioms exists_at_chart

end CodexAIGC.Sec02ResidueFixedNumerator
