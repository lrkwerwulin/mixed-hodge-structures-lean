import CodexAIGCAnalyticZeroLines
import CodexAIGCCoordinateProductDense
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Order.Filter.Finite

noncomputable section
set_option autoImplicit false

open Filter Set Metric ContinuousLinearMap
open scoped Topology BigOperators

namespace CodexAIGC.ComplexAnalysis

private theorem eventually_zero_or_of_eventually_mul_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E} {f g : E → ℂ}
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ g p)
    (hmul : ∀ᶠ x in 𝓝 p, f x * g x = 0) :
    (∀ᶠ x in 𝓝 p, f x = 0) ∨ ∀ᶠ x in 𝓝 p, g x = 0 := by
  by_cases h : ∀ᶠ x in 𝓝 p, f x = 0
  · exact Or.inl h
  right
  have hnear := (hf.eventually_analyticAt.and hg.eventually_analyticAt).and hmul
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨q, hq, hqball⟩ := ((Filter.not_eventually.mp h).and_eventually (ball_mem_nhds p hr)).exists
  have h0 : g =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hqball,
      ((hball hqball).1.1.continuousAt.eventually_ne hq)] with x hx hxne
    exact (mul_eq_zero.mp (hball hx).2).resolve_left hxne
  have hgball : AnalyticOnNhd ℂ g (ball p r) := fun x hx => (hball hx).1.2
  have Heq : Set.EqOn g (fun _ => 0) (ball p r) :=
    hgball.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball p r).isPreconnected hqball h0
  exact Filter.Eventually.mono (ball_mem_nhds p hr) (fun _ hx => Heq hx)

/-- If a neighborhood is covered by finitely many analytic zero loci,
one of their defining functions vanishes on a neighborhood. -/
theorem exists_eventually_zero_of_finite_analytic_cover {E I : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E} (S : Finset I) (f : I → E → ℂ)
    (hA : ∀ i ∈ S, AnalyticAt ℂ (f i) p)
    (hZ : ∀ᶠ z in 𝓝 p, ∃ i ∈ S, f i z = 0) :
    ∃ i ∈ S, ∀ᶠ z in 𝓝 p, f i z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x, i, hi, _⟩ := hZ.exists
    simp at hi
  | @insert i S hi ih =>
    have hp : ∀ᶠ z in 𝓝 p, f i z * (∏ j ∈ S, f j z) = 0 := by
      filter_upwards [hZ] with z hz
      obtain ⟨j, hj, hjz⟩ := hz
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hjz, zero_mul]
      · rw [Finset.prod_eq_zero hj hjz, mul_zero]
    have ha := hA i (Finset.mem_insert_self i S)
    have hb := Finset.analyticAt_fun_prod S (fun j hj => hA j (Finset.mem_insert_of_mem hj))
    rcases eventually_zero_or_of_eventually_mul_zero ha hb hp with h | h
    · exact ⟨i, Finset.mem_insert_self i S, h⟩
    · have h' : ∀ᶠ z in 𝓝 p, ∃ j ∈ S, f j z = 0 :=
        h.mono (fun _ hz => Finset.prod_eq_zero_iff.mp hz)
      obtain ⟨j, hj, hjz⟩ := ih (fun j hj => hA j (Finset.mem_insert_of_mem hj)) h'
      exact ⟨j, Finset.mem_insert_of_mem hj, hjz⟩

private abbrev E (d : ℕ) := Fin d → ℂ

private def projectAlong {d : ℕ} (i : Fin d) (v : E d) : E d →L[ℂ] E d :=
  ContinuousLinearMap.id ℂ (E d) -
    (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).smulRight ((v i)⁻¹ • v)

private theorem projectAlong_apply {d : ℕ} (i : Fin d) (v x : E d) :
    projectAlong i v x = x - (x i / v i) • v := by
  change x - x i • ((v i)⁻¹ • v) = _
  rw [smul_smul, div_eq_mul_inv]

/-- A nontrivial analytic germ whose zero set is contained in a finite
union of coordinate hyperplanes vanishes along a coordinate hyperplane
through any zero at the center. -/
theorem exists_hyperplane_of_analytic_zeros {d : ℕ} {p : E d} {f : E d → ℂ}
    (S : Finset (Fin d)) (hf : AnalyticAt ℂ f p) (hp : f p = 0)
    (hn : ¬ ∀ᶠ z in 𝓝 p, f z = 0)
    (hZ : ∀ᶠ z in 𝓝 p, f z = 0 → ∃ i ∈ S, z i = 0) :
    ∃ i ∈ S, p i = 0 ∧ ∀ᶠ z in 𝓝 p, z i = 0 → f z = 0 := by
  classical
  let active := S.filter (fun i => p i = 0)
  have hactive : ∀ᶠ z in 𝓝 p, ∀ i ∈ S, z i = 0 → p i = 0 := S.eventually_all.mpr (by
    intro i hi
    by_cases hpi : p i = 0
    · exact Eventually.of_forall fun _ _ => hpi
    · exact ((continuous_apply i).continuousAt.eventually_ne hpi).mono fun _ hz hz0 =>
        (hz hz0).elim)
  have hZ' : ∀ᶠ z in 𝓝 p, f z = 0 → ∃ i ∈ active, z i = 0 := by
    filter_upwards [hZ, hactive] with z hz ha he
    obtain ⟨i, hi, hzi⟩ := hz he
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, ha i hi hzi⟩, hzi⟩
  obtain ⟨v, _, hv⟩ := exists_direction_eventually_has_zero hf hp hn
  let M : E d × ℂ → E d := fun t => t.1 + t.2 • v
  have hM : Continuous M := continuous_fst.add (continuous_snd.smul continuous_const)
  have hMp : M (p, 0) = p := by simp [M]
  have hpre : M ⁻¹' {z | f z = 0 → ∃ i ∈ active, z i = 0} ∈ 𝓝 (p, (0 : ℂ)) :=
    hM.continuousAt.preimage_mem_nhds (hMp.symm ▸ hZ')
  rw [nhds_prod_eq] at hpre
  obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hpre
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let g (i : Fin d) : E d → ℂ :=
    if v i = 0 then fun z => z i else f ∘ projectAlong i v
  have hgA (i : Fin d) (hi : i ∈ active) : AnalyticAt ℂ (g i) p := by
    change AnalyticAt ℂ (if v i = 0 then (fun z : E d => z i) else f ∘ projectAlong i v) p
    by_cases hvi : v i = 0
    · rw [if_pos hvi]
      exact (ContinuousLinearMap.proj i : E d →L[ℂ] ℂ).analyticAt p
    · have hpi : p i = 0 := (Finset.mem_filter.mp hi).2
      have hproj : projectAlong i v p = p := by rw [projectAlong_apply, hpi, zero_div, zero_smul, sub_zero]
      rw [if_neg hvi]
      exact (hproj.symm ▸ hf).comp ((projectAlong i v).analyticAt p)
  have hgZ : ∀ᶠ z in 𝓝 p, ∃ i ∈ active, g i z = 0 := by
    filter_upwards [hU, hv r hr] with z hz hz'
    obtain ⟨w, hw, hwf⟩ := hz'
    have hwV : w ∈ V := hrV hw
    have hwprod : (z, w) ∈ U ×ˢ V := ⟨hz, hwV⟩
    have hc := hsub hwprod
    obtain ⟨i, hi, hwi⟩ := hc hwf
    change z i + w * v i = 0 at hwi
    refine ⟨i, hi, ?_⟩
    by_cases hvi : v i = 0
    · simpa only [g, if_pos hvi, hvi, mul_zero, add_zero] using hwi
    · have hw' : -w = z i / v i := (eq_div_iff hvi).mpr (by
        rw [neg_mul]
        linear_combination -hwi)
      have hproj : projectAlong i v z = z + w • v := by
        rw [projectAlong_apply, ← hw', neg_smul, sub_neg_eq_add]
      simpa only [g, if_neg hvi, Function.comp_apply, hproj] using hwf
  obtain ⟨i, hi, he⟩ := exists_eventually_zero_of_finite_analytic_cover active g hgA hgZ
  have hpi := (Finset.mem_filter.mp hi).2
  refine ⟨i, (Finset.mem_filter.mp hi).1, hpi, ?_⟩
  by_cases hvi : v i = 0
  · have hi0 : ∀ᶠ z in 𝓝 p, z i = 0 := he.mono fun z hz => by
      simpa only [g, if_pos hvi] using hz
    have hfreq := mem_closure_iff_frequently.mp (CodexAIGC.CoordinateProductDense.nonzero_coordinates d p)
    obtain ⟨z, hzn, hzz⟩ := (hfreq.and_eventually hi0).exists
    exact (hzn i hzz).elim
  · filter_upwards [he] with z hz hz0
    have hproj : projectAlong i v z = z := by rw [projectAlong_apply, hz0, zero_div, zero_smul, sub_zero]
    simpa only [g, if_neg hvi, Function.comp_apply, hproj] using hz

#print axioms exists_eventually_zero_of_finite_analytic_cover
#print axioms exists_hyperplane_of_analytic_zeros

end CodexAIGC.ComplexAnalysis
