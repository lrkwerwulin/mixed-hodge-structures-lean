import CodexAIGCSec02PointwiseResidueLaw
import CodexAIGCStacksLogLocalGenerationProbe
import CodexAIGCAlternatingCoordinateExpansion

/-! A local numerator in the repaired residue law vanishes on tuples
that are tangent in any one of the specified normal coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter Set TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueNormalAnnihilation

open MixedHodge.PetersSteenbrink.Ch04
open Sec02PointwiseResidueLaw AlternatingCoordinateExpansion
open StacksLogLocalGenerationProbe CoordinatePoleIdentity
attribute [local instance] Classical.propDecidable

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
variable {I : Finset (Fin D.count)} {q : ℕ} {V : Opens X.space}
variable {a : LogarithmicForm D V (I.card+q)} {y : (intersectionModel D I).analytic.space}

private abbrev normal (b : LocalNumerator D I q V a y) (j : Fin I.card) : Fin X.dimension :=
  Fin.castLE (le_trans b.chart.enough b.chart.adapted.branches_le) j

private abbrev value (b : LocalNumerator D I q V a y) :=
  b.numerator.val b.chart.adapted.chart
    (b.chart.adapted.chart.val ((intersectionModel D I).map y))

set_option maxHeartbeats 500000 in
theorem missing_coordinate
    (b : LocalNumerator D I q V a y) (j : Fin I.card)
    (J : Fin (I.card+q) → Fin X.dimension)
    (hJ : normal b j ∉ Set.range J) :
    value b (fun k => Pi.single (J k) 1) = 0 := by
  let c := b.chart.adapted
  let x := (intersectionModel D I).map y
  let z₀ := c.chart.val x
  have hx : x ∈ V := b.openSet_le b.point_mem
  obtain ⟨B,hB,hA,hcoeff⟩ := coefficient_divisibility D V (I.card+q) a x hx c
  have hz₀ : z₀ ∈ chartDomain X b.openSet c.chart := by
    refine ⟨c.chart.val.map_source c.contains,?_⟩
    change c.chart.val.symm (c.chart.val x) ∈ interior (b.openSet : Set X.space)
    have hr : c.chart.val.symm (c.chart.val x) = x := c.chart.val.left_inv c.contains
    rw [hr,b.openSet.isOpen.interior_eq]
    exact b.point_mem
  have hN := b.numerator.property.2 c.chart z₀ hz₀
  have hEq (z : Coordinates X) : localEquation c z =
      ∏ t : Fin I.card, z (normal b t) := by
    unfold localEquation
    exact Fintype.prod_equiv (finCongr b.branch_count) _ _ (fun t => congrArg z (Fin.ext rfl))
  have hvalue : value b = B z₀ := by
    change b.numerator.val c.chart z₀ = B z₀
    refine CoordinateProductDense.extend_equality (branches c) z₀ hN.continuousAt hB.continuousAt ?_
    filter_upwards [hA, SimplePoleFixedChartProbe.nonzero_domain D b.openSet x b.point_mem c]
      with z hz hzD hne
    have he : localEquation c z ≠ 0 := fun h => hne ((product_branches (D := D) c z).trans h)
    exact (b.numerator_eq z (hzD he)).trans (by rw [hz he, hEq z])
  let t := Fin.castLE b.chart.enough j
  have hmem : normal b j ∈ branches c := Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
  have hl : c.label t = orderedLabel I j := b.chart.first_labels j
  have hx' : x ∈ D.component (orderedLabel I j) :=
    ((intersectionModel D I).underlying y).property (orderedLabel I j) (orderedLabel_mem I j)
  obtain ⟨s,hs,hzero⟩ := (c.component_equation (orderedLabel I j) x c.contains).mp hx'
  have hst : s = t := c.label.injective (hs.trans hl.symm)
  have hcoord : z₀ (normal b j) = 0 := by
    subst s
    exact hzero
  obtain ⟨g,_,hg⟩ := hcoeff J
  have hp : (∏ i ∈ (branches c).filter (fun i => i ∉ Set.range J), z₀ i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hmem,hJ⟩) hcoord
  change _ = 0
  rw [hvalue, mem_of_mem_nhds hg, hp, zero_mul]

/-- The actual numerator in the pointwise law kills a tuple when all its
vectors are tangent to one of the ordered coordinate hyperplanes. -/
theorem vanishes_on_tangent_tuple (b : LocalNumerator D I q V a y) (j : Fin I.card)
    (v : Fin (I.card+q) → Coordinates X)
    (h : ∀ k, v k (normal b j) = 0) : value b v = 0 := by
  have hexp := sorted_expansion (value b).toAlternatingMap v
  change value b v = ∑ J : SortedIndex X.dimension (I.card+q),
    value b (fun k => Pi.single (J.val k) 1) * Matrix.det (fun i k => v k (J.val i)) at hexp
  rw [hexp]
  apply Finset.sum_eq_zero
  intro J _
  by_cases hJ : normal b j ∈ Set.range J.val
  · obtain ⟨i,hi⟩ := hJ
    have hd : Matrix.det (fun i k => v k (J.val i)) = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i (fun k => by change v k (J.val i) = 0; rw [hi]; exact h k)
    rw [hd,mul_zero]
  · rw [missing_coordinate b j J.val hJ,zero_mul]

#print axioms vanishes_on_tangent_tuple

end CodexAIGC.Sec02ResidueNormalAnnihilation
