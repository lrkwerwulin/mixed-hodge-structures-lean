import CodexAIGCLogarithmicTopWeightSplit
import CodexAIGCLogarithmicChartReassembly
import CodexAIGCHolomorphicChartRealization
import CodexAIGCCoordinateProductDense

noncomputable section
set_option autoImplicit false

open Filter TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.Sec02ResidueFaceReassembly

open MixedHodge.PetersSteenbrink.Ch04
open AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
open AnalyticCoordinateFaceRestriction LogarithmicCoordinateWeight
open LogarithmicTopWeightSplit LogarithmicWeightChartExpansion

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

/-- Extend vanishing from the clean locus to the coordinate face by
continuity in the coordinates outside that face. -/
theorem vanish_on_face_of_clean {d : ℕ} {A : Type} [TopologicalSpace A] [T2Space A] [Zero A]
    (B K : Finset (Fin d)) {z₀ : E d} (f : E d → A)
    (hc : ∀ᶠ z in 𝓝 z₀, ContinuousAt f z)
    (hclean : ∀ᶠ z in 𝓝 z₀, (∀ j ∈ K, z j = 0) →
      (∀ j ∈ B \ K, z j ≠ 0) → f z = 0) :
    ∀ᶠ z in 𝓝 z₀, (∀ j ∈ K, z j = 0) → f z = 0 := by
  filter_upwards [hc, hclean.eventually_nhds] with z hzcont hnear hzero
  have hP : project K z = z := project_eq_self hzero
  have hp : Tendsto (project K) (𝓝 z) (𝓝 z) := by
    simpa only [hP] using ((project K).continuous.continuousAt (x := z)).tendsto
  have hc' : ContinuousAt f (project K z) := hP.symm ▸ hzcont
  have heq : ∀ᶠ w in 𝓝 z, (∏ j ∈ B \ K, w j) ≠ 0 → f (project K w) = 0 := by
    filter_upwards [hp.eventually hnear] with w hw hwprod
    refine hw (fun j hj => by simp only [project_apply, if_pos hj]) ?_
    intro j hj
    rw [project_apply, if_neg (Finset.mem_sdiff.mp hj).2]
    exact Finset.prod_ne_zero_iff.mp hwprod j hj
  have h := CoordinateProductDense.extend_equality (B \ K) z
    (f := fun w => f (project K w)) (g := fun _ => 0)
    (hc'.comp (project K).continuous.continuousAt) continuousAt_const heq
  simpa only [hP] using h

private theorem top_tuple_expansion {q m : ℕ}
    (a : ↥(faces c (m + 1)) → Coordinates X → Alt X q)
    (ha : ∀ K, AnalyticAt ℂ (a K) (c.chart.val x))
    (hfaces : ∀ K : ↥(faces c (m + 1)), ∀ᶠ z in 𝓝 (c.chart.val x),
      (∀ j ∈ K.val, z j = 0) → (a K z).compContinuousLinearMap (project K.val) = 0)
    (J : SortedIndex X.dimension (q + (m + 1))) :
    Expansion (tupleBranches c J.val) m (c.chart.val x)
      (fun z => LogarithmicNormalExpansion.sum (normals c) a z (coordinateTuple J.val)) := by
  have hsubset (K : ↥(faces c (m + 1))) :
      coordinateSet (normals c K) ⊆ branches c := by
    rw [coordinateSet_normals]
    exact face_subset c K
  have hface (K : ↥(faces c (m + 1))) : ∀ᶠ z in 𝓝 (c.chart.val x),
      (∀ j ∈ coordinateSet (normals c K), z j = 0) →
        (a K z).compContinuousLinearMap (project (coordinateSet (normals c K))) = 0 := by
    rw [coordinateSet_normals]
    exact hfaces K
  have h := LogarithmicNormalExpansion.lower_at_tuple (normals c)
    (normals_injective c) (normals_distinct c) a (branches c) hsubset ha hface
    J.val J.property.injective
  have hbranches : branches c ∩ coordinateSet J.val = tupleBranches c J.val := by
    ext j
    simp only [branches, tupleBranches, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      and_comm]
  rw [hbranches] at h
  exact h

set_option maxHeartbeats 620000 in
/-- If the tangential restriction of each top coefficient vanishes on
its coordinate face near the chart center, the sum of the top terms has
an expression of one lower weight on a common neighborhood. -/
theorem top_sum_has_lower_expression {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (a : ↥(faces c (m + 1)) → Coordinates X → Alt X q)
    (ha : ∀ K, AnalyticAt ℂ (a K) (c.chart.val x))
    (hfaces : ∀ K : ↥(faces c (m + 1)), ∀ᶠ z in 𝓝 (c.chart.val x),
      (∀ j ∈ K.val, z j = 0) → (a K z).compContinuousLinearMap (project K.val) = 0) :
    ∃ U : Opens X.space, U ≤ V ∧ x ∈ U ∧
      ∃ b : LocalLogExpression c U (q + (m + 1)) m,
        ∀ z ∈ chartDomain X U c.chart,
          (∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0) →
          b.evaluate z = LogarithmicNormalExpansion.sum (normals c) a z :=
  LogarithmicChartReassembly.exists_expression V hx _ (top_tuple_expansion c a ha hfaces)

set_option maxHeartbeats 620000 in
/-- Reassemble the original lower-weight summand together with the top
terms whose tangential coefficients vanish on their coordinate faces. -/
theorem decomposition_has_lower_expression {q m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (b : LocalLogExpression c V (q + (m + 1)) m)
    (a : ↥(faces c (m + 1)) → Coordinates X → Alt X q)
    (ha : ∀ K, AnalyticAt ℂ (a K) (c.chart.val x))
    (hfaces : ∀ K : ↥(faces c (m + 1)), ∀ᶠ z in 𝓝 (c.chart.val x),
      (∀ j ∈ K.val, z j = 0) → (a K z).compContinuousLinearMap (project K.val) = 0) :
    ∃ U : Opens X.space, U ≤ V ∧ x ∈ U ∧
      ∃ e : LocalLogExpression c U (q + (m + 1)) m,
        ∀ z ∈ chartDomain X U c.chart,
          (∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0) →
          e.evaluate z = b.evaluate z + LogarithmicNormalExpansion.sum (normals c) a z := by
  apply LogarithmicChartReassembly.exists_expression V hx
  intro J
  have hz₀ := HolomorphicChartRealization.value_mem c.chart hx c.contains
  have hb := normalized (c.chart.val x) hz₀ b J.val J.property.injective
  simpa only [ContinuousAlternatingMap.add_apply] using hb.add (top_tuple_expansion c a ha hfaces J)

#print axioms top_sum_has_lower_expression
#print axioms decomposition_has_lower_expression
#print axioms vanish_on_face_of_clean

end CodexAIGC.Sec02ResidueFaceReassembly
