import CodexAIGCLogarithmicTopWeightSplit
import CodexAIGCLogarithmicChartReassembly
import CodexAIGCHolomorphicChartRealization

noncomputable section
set_option autoImplicit false
open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicLocalTopDecomposition

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  AlternatingCoordinateExpansion AlternatingCoordinateWedgeCoefficient
  LogarithmicWeightChartExpansion LogarithmicCoordinateWeight
  LogarithmicTopWeightSplit CoordinateDeterminantWedge

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x)

private theorem clear_term {B K : Finset (Fin X.dimension)} (hK : K ⊆ B)
    {z : Coordinates X} (hz : ∀ i ∈ B, z i ≠ 0) (a : ℂ) :
    (∏ i ∈ B, z i) * ((∏ i ∈ K, (z i)⁻¹) * a) = (∏ i ∈ B \ K, z i) * a := by
  have h : (∏ i ∈ K, z i) * (∏ i ∈ K, (z i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i hi => mul_inv_cancel₀ (hz i (hK hi)))
  rw [← Finset.prod_sdiff hK (f := z), mul_assoc, ← mul_assoc (∏ i ∈ K, z i), h, one_mul]

private theorem sum_split {ι A : Type} [DecidableEq ι] [AddCommMonoid A]
    (S T : Finset ι) (f : ι → A) (h : S ⊆ T) :
    (∑ i ∈ T, f i) = (∑ i ∈ S, f i) + ∑ i ∈ T \ S, f i := by
  classical
  calc
    _ = (∑ i ∈ T \ S, f i) + ∑ i ∈ S, f i := (Finset.sum_sdiff (f := f) h).symm
    _ = _ := add_comm _ _

set_option maxHeartbeats 900000 in
/-- An original logarithmic form expression splits locally into a lower
weight expression and a sum over the actual maximal normal faces. -/
theorem decompose (q m : ℕ) (V : Opens X.space) (hx : x ∈ V)
    (e : LocalLogExpression c V (q+(m+1)) (m+1)) :
    ∃ (W : Opens X.space), W ≤ V ∧ x ∈ W ∧
      ∃ (b : LocalLogExpression c W (q+(m+1)) m)
        (a : ↥(faces c (m+1)) → Coordinates X → Alt X q),
        (∀ K, AnalyticAt ℂ (a K) (c.chart.val x)) ∧
        ∀ z ∈ chartDomain X W c.chart, (∀ i ∈ branches c, z i ≠ 0) →
          e.evaluate z = b.evaluate z + LogarithmicNormalExpansion.sum (normals c (m := m+1)) a z := by
  classical
  let S := SortedIndex X.dimension (q+(m+1))
  let B (J : S) := tupleBranches c J.val
  let z₀ := c.chart.val x
  have hz₀ : z₀ ∈ chartDomain X V c.chart :=
    HolomorphicChartRealization.value_mem c.chart hx c.contains
  have h (J : S) : Expansion (B J) (m+1) z₀ (fun z => e.evaluate z (coordinateTuple J.val)) :=
    normalized z₀ hz₀ e J.val J.property.injective
  choose g hA hE using h
  have hA' : ∀ᶠ z in 𝓝 z₀, ∀ J : S, ∀ K ∈ allowed (B J) (m+1),
      AnalyticAt ℂ (g J K) z :=
    Filter.eventually_all.2 (fun J => (Filter.eventually_all_finset _).2
      (fun K hK => (hA J K hK).eventually_analyticAt))
  have hE' : ∀ᶠ z in 𝓝 z₀, ∀ J : S, (∀ i ∈ B J, z i ≠ 0) →
      (∏ i ∈ B J, z i) * e.evaluate z (coordinateTuple J.val) =
        ∑ K ∈ allowed (B J) (m+1), (∏ i ∈ B J \ K, z i) * g J K z :=
    Filter.eventually_all.2 hE
  obtain ⟨O,hO,ho,hxO⟩ := eventually_nhds_iff.1 (hA'.and hE')
  let f := c.chart.val
  let W : Opens X.space := V ⊓ ⟨f.source ∩ f ⁻¹' O, f.isOpen_inter_preimage ho⟩
  have hW : (W : Set X.space) ⊆ f.source := fun _ hy => hy.2.1
  have hdomain (z : Coordinates X) (hz : z ∈ chartDomain X W c.chart) : z ∈ O := by
    have hm : f.symm z ∈ W := interior_subset hz.2
    have hp := hm.2.2
    change f (f.symm z) ∈ O at hp
    rwa [f.right_inv hz.1] at hp
  let term (J : S) (K : Finset (Fin X.dimension)) (z : Coordinates X) : Alt X (q+(m+1)) :=
    ((∏ i ∈ K, (z i)⁻¹) * g J K z) • determinant J.val
  let low (J : S) (z : Coordinates X) := ∑ K ∈ allowed (B J) m, term J K z
  have hlow (J : S) : allowed (B J) m ⊆ allowed (B J) (m+1) :=
    fun K hK => mem_allowed.2 ⟨(mem_allowed.1 hK).1,(mem_allowed.1 hK).2.trans (Nat.le_succ m)⟩
  have hterm (J : S) : ∃ b : LocalLogExpression c W (q+(m+1)) m,
      ∀ z ∈ chartDomain X W c.chart, b.evaluate z = low J z := by
    apply LogarithmicExpressionSum.finiteSum
    intro K hK
    have han : AnalyticOnNhd ℂ (g J K) (chartDomain X W c.chart) := fun z hz =>
      (hO z (hdomain z hz)).1 J K (hlow J hK)
    obtain ⟨b,hb⟩ := LogarithmicFaceMonomialRealization.realize hW J.val J.property.injective K
      (mem_allowed.1 hK).1 (g J K) han
    obtain ⟨b',hb'⟩ := LogarithmicExpressionSum.increase (mem_allowed.1 hK).2 b
    exact ⟨b',fun z hz => (hb' z).trans (hb z hz)⟩
  obtain ⟨b,hb⟩ := LogarithmicExpressionSum.finiteSum (Finset.univ : Finset S) low (fun J _ => hterm J)
  obtain ⟨a,ha,haE⟩ := LogarithmicTopWeightSplit.from_series c q m g hA
  refine ⟨W,inf_le_left,⟨hx,c.contains,hxO⟩,b,a,ha,fun z hz hn => ?_⟩
  have hcoeff (J : S) : e.evaluate z (coordinateTuple J.val) =
      ∑ K ∈ allowed (B J) (m+1), (∏ i ∈ K, (z i)⁻¹) * g J K z := by
    have hBn (i : Fin X.dimension) (hi : i ∈ B J) : z i ≠ 0 :=
      hn i (Finset.mem_filter.2 ⟨Finset.mem_univ _,(Finset.mem_filter.1 hi).2⟩)
    apply mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 hBn)
    rw [(hO z (hdomain z hz)).2 J hBn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K hK
    exact (clear_term (mem_allowed.1 hK).1 hBn (g J K z)).symm
  have hsum : e.evaluate z = ∑ J : S, ∑ K ∈ allowed (B J) (m+1), term J K z := by
    apply ContinuousAlternatingMap.ext
    intro v
    have he := sorted_expansion (e.evaluate z).toAlternatingMap v
    change e.evaluate z v = ∑ J : S, e.evaluate z (coordinateTuple J.val) *
      Matrix.det (fun i j => v j (J.val i)) at he
    rw [he]
    simp only [ContinuousAlternatingMap.sum_apply]
    apply Finset.sum_congr rfl
    intro J _
    rw [hcoeff J]
    simp only [term, ContinuousAlternatingMap.smul_apply, determinant_apply,
      smul_eq_mul, Finset.sum_mul]
  rw [hsum, hb z hz, haE z, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro J _
  change (∑ K ∈ allowed (B J) (m+1), term J K z) =
    (∑ K ∈ allowed (B J) m, term J K z) +
      ∑ K ∈ allowed (B J) (m+1) \ allowed (B J) m, term J K z
  let L := allowed (B J) m
  let T := allowed (B J) (m+1)
  have hh : L ⊆ T := hlow J
  exact sum_split L T (fun K => term J K z) hh

#print axioms decompose

end CodexAIGC.LogarithmicLocalTopDecomposition
