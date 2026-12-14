import CodexAIGCCh04Sec01LocalStatementsCore
import CodexAIGCScaledAlternatingPole
import CodexAIGCSimplePoleFixedChartProbe
import CodexAIGCChartDomainFromOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open Filter TopologicalSpace
open scoped Topology BigOperators

namespace CodexAIGC.LogarithmicCoordinateNormalization

open MixedHodge.PetersSteenbrink.Ch04 StacksLogLocalGenerationProbe
open ComplexAnalysis ChartDomainFromOpen CoordinatePoleIdentity

theorem mem_branches {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) (i : Fin X.dimension) :
    i ∈ branches c ↔ i.val < c.branches := by
  simp only [branches, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩

private theorem basis_scaled {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
    {x : X.space} (c : AdaptedChart D.component x) {p : ℕ} (J : LocalFormIndex X p)
    (z : Coordinates X) (hn : product (branches c) z ≠ 0)
    (v : Fin p → Coordinates X) :
    logBasisAlt c p J z (fun j => logCoordinateScaling (branches c) z (v j)) =
      CoordinateDeterminantWedge.determinant J.val v := by
  rw [logBasisAlt, (Classical.choose_spec (exists_logBasisAlt c p J z)),
    CoordinateDeterminantWedge.determinant_apply, logBasisValue]
  congr 1
  funext i j
  rw [logCoordinateScaling_apply]
  by_cases h : (J.val i).val < c.branches
  · have hi : J.val i ∈ branches c := (mem_branches c _).mpr h
    have hne := Finset.prod_ne_zero_iff.mp hn _ hi
    rw [if_pos h, if_pos hi, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  · have hi : J.val i ∉ branches c := fun hi => h ((mem_branches c _).mp hi)
    rw [if_neg h, if_neg hi, one_mul]

/-- The components of a logarithmic form on logarithmic tangent vectors
extend as ordinary holomorphic alternating coefficients in the chart. -/
theorem exists_analytic_normalized_form {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
    (O : Opens X.space) (p : ℕ) (a : LogarithmicForm D O p)
    {x : X.space} (hx : x ∈ O) (c : AdaptedChart D.component x) :
    ∃ B : Coordinates X → Alt X p, AnalyticAt ℂ B (c.chart.val x) ∧
      ∀ᶠ z in 𝓝 (c.chart.val x), product (branches c) z ≠ 0 →
        ∀ v : Fin p → Coordinates X,
          B z v = a.val.val c.chart z (fun j => logCoordinateScaling (branches c) z (v j)) := by
  obtain ⟨U, _, hxU, _, coeff, h⟩ := logarithmic_local_free_basis D O p a x hx c
  let B (z : Coordinates X) : Alt X p := ∑ J : LocalFormIndex X p,
    zeroFormValue (coeff J) c.chart z • CoordinateDeterminantWedge.determinant J.val
  refine ⟨B, ?_, ?_⟩
  · have hz := coordinate_mem c.chart U ⟨x, hxU⟩ c.contains
    apply Finset.analyticAt_fun_sum
    intro J _
    have hA := (coeff J).property.2 c.chart _ hz
    let v : Fin 0 → Coordinates X := fun i => Fin.elim0 i
    have hA' : AnalyticAt ℂ (fun z => zeroFormValue (coeff J) c.chart z) (c.chart.val x) :=
      ((AlternatingCoordinateAnalytic.evaluation v).analyticAt _).comp hA
    exact hA'.smul analyticAt_const
  · filter_upwards [SimplePoleFixedChartProbe.nonzero_domain D U x hxU c] with z hz hn
    intro v
    have hne : localEquation c z ≠ 0 := by simpa only [product_branches] using hn
    rw [h.1 _ (hz hne)]
    simp only [B, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      basis_scaled c _ z hn]

#print axioms exists_analytic_normalized_form

end CodexAIGC.LogarithmicCoordinateNormalization
