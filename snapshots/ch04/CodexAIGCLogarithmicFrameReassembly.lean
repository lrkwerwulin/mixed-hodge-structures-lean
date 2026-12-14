import CodexAIGCLogarithmicCoordinateFrame
import CodexAIGCLogarithmicFaceMonomialRealization
import CodexAIGCLogarithmicExpressionSum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter
open scoped Topology BigOperators

namespace CodexAIGC.LogarithmicFrameReassembly

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  CoordinateDivisionCoefficients LogarithmicCoordinateFrame
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicWeightChartExpansion

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x) (K : Finset (Fin X.dimension))
  {p : ℕ}

private def activeInTuple (J : Fin p → Fin X.dimension) : Finset (Fin X.dimension) :=
  (coordinateSet J).filter fun i => i ∈ K

private theorem active_subset (hK : ∀ i ∈ K, i.val < c.branches) (J : Fin p → Fin X.dimension) :
    activeInTuple K J ⊆ tupleBranches c J := by
  intro i hi
  obtain ⟨hJ, hki⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hJ,hK i hki⟩

private theorem active_card_le (J : Fin p → Fin X.dimension) :
    (activeInTuple K J).card ≤ p := by
  calc
    _ ≤ (coordinateSet J).card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
    _ = p := by simp

private theorem scalar_product (J : Fin p → Fin X.dimension) (hJ : Function.Injective J)
    (z : Coordinates X) :
    (∏ j : Fin p, if J j ∈ K then z (J j) else 1) =
      ∏ i ∈ activeInTuple K J, z i := by
  rw [activeInTuple, Finset.prod_filter, coordinateSet, Finset.prod_image hJ.injOn]

private theorem coordinate_value (J : Fin p → Fin X.dimension) (hJ : Function.Injective J)
    {z : Coordinates X} (hz : ∀ i ∈ K, z i ≠ 0) (a : Alt X p) :
    a (coordinateTuple J) =
      (∏ i ∈ activeInTuple K J, (z i)⁻¹) * a (fun j => frame K (J j) z) := by
  have h : (∏ i ∈ activeInTuple K J, (z i)⁻¹) * (∏ i ∈ activeInTuple K J, z i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i hi => inv_mul_cancel₀ (hz i (Finset.mem_filter.mp hi).2)
  simp only [frame_eq_smul, ContinuousAlternatingMap.map_smul_univ, smul_eq_mul]
  rw [scalar_product K J hJ, ← mul_assoc, h, one_mul]
  rfl

set_option maxHeartbeats 1000000 in
/-- Holomorphic coefficients in the active logarithmic frame realize an original
local logarithmic expression of weight at most the form degree. -/
theorem exists_expression (V : Opens X.space) (hx : x ∈ V)
    (hK : ∀ i ∈ K, i.val < c.branches) (a : Coordinates X → Alt X p)
    (g : SortedIndex X.dimension p → Coordinates X → ℂ)
    (hg : ∀ J, AnalyticAt ℂ (g J) (c.chart.val x))
    (he : ∀ᶠ z in 𝓝 (c.chart.val x), (∀ i ∈ K, z i ≠ 0) → ∀ J,
      a z (fun j => frame K (J.val j) z) = g J z) :
    ∃ W : Opens X.space, W ≤ V ∧ x ∈ W ∧ (W : Set X.space) ⊆ c.chart.val.source ∧
      ∃ e : LocalLogExpression c W p p, ∀ z ∈ chartDomain X W c.chart,
        (∀ i ∈ K, z i ≠ 0) → e.evaluate z = a z := by
  classical
  let S := SortedIndex X.dimension p
  have han : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ J, AnalyticAt ℂ (g J) z :=
    eventually_all.2 (fun J => (hg J).eventually_analyticAt)
  obtain ⟨O,hO,ho,hxo⟩ := eventually_nhds_iff.1 (han.and he)
  let f := c.chart.val
  let W : Opens X.space := V ⊓ ⟨f.source ∩ f ⁻¹' O, f.isOpen_inter_preimage ho⟩
  have hW : (W : Set X.space) ⊆ f.source := fun _ hy => hy.2.1
  have hdom (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart) : z ∈ O := by
    have hy : f.symm z ∈ W := interior_subset hz.2
    have hm := hy.2.2
    change f (f.symm z) ∈ O at hm
    rwa [f.right_inv hz.1] at hm
  let term (J : S) (z : Coordinates X) :=
    ((∏ i ∈ activeInTuple K J.val, (z i)⁻¹) * g J z) • CoordinateDeterminantWedge.determinant J.val
  have hterm (J : S) : ∃ e : LocalLogExpression c W p p,
      ∀ z ∈ chartDomain X W c.chart, e.evaluate z = term J z := by
    have hA : AnalyticOnNhd ℂ (g J) (chartDomain X W c.chart) := fun z hz => (hO z (hdom z hz)).1 J
    obtain ⟨e,hE⟩ := LogarithmicFaceMonomialRealization.realize hW J.val J.property.injective
      (activeInTuple K J.val) (active_subset c K hK J.val) (g J) hA
    obtain ⟨b,hb⟩ := LogarithmicExpressionSum.increase (active_card_le K J.val) e
    exact ⟨b,fun z hz => (hb z).trans (hE z hz)⟩
  obtain ⟨e,heval⟩ := LogarithmicExpressionSum.finiteSum (Finset.univ : Finset S) term (fun J _ => hterm J)
  refine ⟨W,inf_le_left,⟨hx,c.contains,hxo⟩,hW,e,fun z hz hnonzero => ?_⟩
  rw [heval z hz]
  apply ContinuousAlternatingMap.ext
  intro v
  have h := sorted_expansion (a z).toAlternatingMap v
  change a z v = ∑ J : S, a z (coordinateTuple J.val) * Matrix.det (fun i j => v j (J.val i)) at h
  rw [h]
  simp only [ContinuousAlternatingMap.sum_apply, term, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, CoordinateDeterminantWedge.determinant_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [coordinate_value K J.val J.property.injective hnonzero, (hO z (hdom z hz)).2 hnonzero J]

#print axioms exists_expression

end CodexAIGC.LogarithmicFrameReassembly
