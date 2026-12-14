import CodexAIGCLogarithmicFaceMonomialRealization
import CodexAIGCLogarithmicExpressionSum

noncomputable section
set_option autoImplicit false

open scoped Topology BigOperators
open Filter

namespace CodexAIGC.LogarithmicChartReassembly

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  LogarithmicWeightChartExpansion LogarithmicCoordinateWeight
  AlternatingCoordinateWedgeCoefficient

variable {X : AnalyticManifold} {N : ℕ} {D : Fin N → Set X.space}
  {x : X.space} {c : AdaptedChart D x}

private theorem clear_monomial {d : ℕ} {B A : Finset (Fin d)} (hA : A ⊆ B)
    {z : Fin d → ℂ} (hn : ∀ i ∈ B, z i ≠ 0) (g : ℂ) :
    (∏ i ∈ B, z i) * ((∏ i ∈ A, (z i)⁻¹) * g) = (∏ i ∈ B \ A, z i) * g := by
  have hp : (∏ i ∈ A, z i) * (∏ i ∈ A, (z i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i hi => mul_inv_cancel₀ (hn i (hA hi)))
  rw [← Finset.prod_sdiff hA (f := z), mul_assoc, ← mul_assoc (∏ i ∈ A, z i), hp, one_mul]

/-- A form whose coefficients admit normalized expansions of weight m is
represented by an original local logarithmic expression on a common
neighborhood, on the complement of the coordinate divisor. -/
theorem exists_expression {p m : ℕ} (V : Opens X.space) (hx : x ∈ V)
    (f : Coordinates X → Alt X p)
    (h : ∀ J : AlternatingCoordinateExpansion.SortedIndex X.dimension p,
      Expansion (tupleBranches c J.val) m (c.chart.val x)
        (fun z => f z (coordinateTuple J.val))) :
    ∃ U : Opens X.space, U ≤ V ∧ x ∈ U ∧
      ∃ b : LocalLogExpression c U p m,
        ∀ z ∈ chartDomain X U c.chart,
          (∀ i : Fin c.branches, z (Fin.castLE c.branches_le i) ≠ 0) → b.evaluate z = f z := by
  classical
  let S := AlternatingCoordinateExpansion.SortedIndex X.dimension p
  let B (J : S) := tupleBranches c J.val
  choose a ha hr using h
  have hA : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ J : S, ∀ K ∈ allowed (B J) m,
      AnalyticAt ℂ (a J K) z :=
    Filter.eventually_all.2 (fun J => (Filter.eventually_all_finset _).2
      (fun K hK => (ha J K hK).eventually_analyticAt))
  have hR : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ J : S, (∀ i ∈ B J, z i ≠ 0) →
      (∏ i ∈ B J, z i) * f z (coordinateTuple J.val) =
        ∑ K ∈ allowed (B J) m, (∏ i ∈ B J \ K, z i) * a J K z :=
    Filter.eventually_all.2 hr
  obtain ⟨O, hO, ho, hxo⟩ := eventually_nhds_iff.1 (hA.and hR)
  let e := c.chart.val
  let U : Opens X.space := V ⊓ ⟨e.source ∩ e ⁻¹' O, e.isOpen_inter_preimage ho⟩
  have hU : (U : Set X.space) ⊆ e.source := fun _ hy => hy.2.1
  have hdomain (z : Coordinates X) (hz : z ∈ chartDomain X U c.chart) : z ∈ O := by
    have hi : e.symm z ∈ U := interior_subset hz.2
    have hp := hi.2.2
    change e (e.symm z) ∈ O at hp
    rwa [e.right_inv hz.1] at hp
  let term (J : S) (K : Finset (Fin X.dimension)) (z : Coordinates X) : Alt X p :=
    ((∏ i ∈ K, (z i)⁻¹) * a J K z) • CoordinateDeterminantWedge.determinant J.val
  let terms (J : S) (z : Coordinates X) : Alt X p := ∑ K ∈ allowed (B J) m, term J K z
  have hterm (J : S) : ∃ b : LocalLogExpression c U p m,
      ∀ z ∈ chartDomain X U c.chart, b.evaluate z = terms J z := by
    apply LogarithmicExpressionSum.finiteSum
    intro K hK
    obtain ⟨hKB, hKm⟩ := mem_allowed.1 hK
    have han : AnalyticOnNhd ℂ (a J K) (chartDomain X U c.chart) :=
      fun z hz => (hO z (hdomain z hz)).1 J K hK
    obtain ⟨b, hb⟩ := LogarithmicFaceMonomialRealization.realize hU J.val
      J.property.injective K hKB (a J K) han
    obtain ⟨b', hb'⟩ := LogarithmicExpressionSum.increase hKm b
    exact ⟨b', fun z hz => (hb' z).trans (hb z hz)⟩
  obtain ⟨b, hb⟩ := LogarithmicExpressionSum.finiteSum (Finset.univ : Finset S) terms
    (fun J _ => hterm J)
  refine ⟨U, inf_le_left, ⟨hx, c.contains, hxo⟩, b, fun z hz hn => ?_⟩
  have hcoeff (J : S) : f z (coordinateTuple J.val) =
      ∑ K ∈ allowed (B J) m, (∏ i ∈ K, (z i)⁻¹) * a J K z := by
    have hBn (i : Fin X.dimension) (hi : i ∈ B J) : z i ≠ 0 := by
      let j : Fin c.branches := ⟨i.val, (Finset.mem_filter.1 hi).2⟩
      exact (Fin.ext rfl : Fin.castLE c.branches_le j = i) ▸ hn j
    have hp : (∏ i ∈ B J, z i) ≠ 0 := Finset.prod_ne_zero_iff.2 hBn
    apply mul_left_cancel₀ hp
    rw [(hO z (hdomain z hz)).2 J hBn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro K hK
    exact (clear_monomial (mem_allowed.1 hK).1 hBn (a J K z)).symm
  rw [hb z hz]
  ext v
  have hex := AlternatingCoordinateExpansion.sorted_expansion (f z).toAlternatingMap v
  change f z v = ∑ J : S, f z (coordinateTuple J.val) *
    Matrix.det (fun i j => v j (J.val i)) at hex
  rw [hex]
  simp only [ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro J _
  rw [hcoeff J]
  simp only [terms, term, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    CoordinateDeterminantWedge.determinant_apply, smul_eq_mul, Finset.sum_mul]

#print axioms exists_expression

end CodexAIGC.LogarithmicChartReassembly
