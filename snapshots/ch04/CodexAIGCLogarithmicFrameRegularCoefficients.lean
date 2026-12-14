import CodexAIGCLogarithmicCoordinateFrame
import CodexAIGCCh04Sec01LocalStatementsCore
import CodexAIGCHolomorphicChartRealization
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace CodexAIGC.LogarithmicFrameRegularCoefficients

open TopologicalSpace MixedHodge.PetersSteenbrink.Ch04
  CoordinateDivisionCoefficients LogarithmicCoordinateFrame

variable {X : AnalyticManifold} {D : SimpleNormalCrossingDivisor X}
  {x : X.space} (c : AdaptedChart D.component x) (K : Finset (Fin X.dimension))

private def inactiveScale (i : Fin X.dimension) (z : Coordinates X) : ℂ :=
  if i.val < c.branches ∧ i ∉ K then (z i)⁻¹ else 1

private theorem inactiveScale_analytic {i : Fin X.dimension} {z₀ : Coordinates X}
    (h : i.val < c.branches → i ∉ K → z₀ i ≠ 0) :
    AnalyticAt ℂ (inactiveScale c K i) z₀ := by
  by_cases hi : i.val < c.branches ∧ i ∉ K
  · have hp : AnalyticAt ℂ (fun z : Coordinates X => z i) z₀ :=
      (ContinuousLinearMap.proj i : Coordinates X →L[ℂ] ℂ).analyticAt z₀
    have he : inactiveScale c K i = fun z : Coordinates X => (z i)⁻¹ :=
      funext (fun z => if_pos hi)
    rw [he]
    exact hp.inv (h hi.1 hi.2)
  · have he : inactiveScale c K i = fun _ : Coordinates X => 1 :=
      funext (fun z => if_neg hi)
    rw [he]
    exact analyticAt_const

private theorem basis_value {p : ℕ} (J : LocalFormIndex X p) (L : Fin p → Fin X.dimension)
    (hK : ∀ i ∈ K, i.val < c.branches) (z : Coordinates X)
    (hz : ∀ i ∈ K, z i ≠ 0) :
    logBasisAlt c p J z (fun j => frame K (L j) z) =
      (∏ i : Fin p, inactiveScale c K (J.val i) z) *
        Matrix.det (fun i j => normal (L j) (J.val i)) := by
  rw [logBasisAlt, Classical.choose_spec (exists_logBasisAlt c p J z)]
  unfold logBasisValue
  rw [← Matrix.det_mul_column]
  congr 1
  funext a b
  change (if (J.val a).val < c.branches then (z (J.val a))⁻¹ * frame K (L b) z (J.val a)
      else frame K (L b) z (J.val a)) =
    inactiveScale c K (J.val a) z * normal (L b) (J.val a)
  rw [frame_eq_smul]
  by_cases hab : J.val a = L b
  · rw [hab]
    by_cases hk : L b ∈ K
    · simp [normal, inactiveScale, hk, hK _ hk, inv_mul_cancel₀ (hz _ hk)]
    · by_cases hB : (L b).val < c.branches <;> simp [normal, inactiveScale, hk, hB]
  · simp [normal, Pi.single_eq_of_ne hab]

/-- Logarithmic coefficients in the actual adapted chart extend holomorphically
in the frame that scales exactly the branches passing through the center. -/
theorem extends_coefficients {V : Opens X.space} {p : ℕ} (a : LogarithmicForm D V p) (hx : x ∈ V)
    (hK : ∀ i ∈ K, i.val < c.branches)
    (hreg : ∀ i, i.val < c.branches → i ∉ K → c.chart.val x i ≠ 0) :
    ∃ O : Opens X.space, O ≤ V ∧ x ∈ O ∧ (O : Set X.space) ⊆ c.chart.val.source ∧
      ∃ g : (Fin p → Fin X.dimension) → Coordinates X → ℂ,
        (∀ L, AnalyticAt ℂ (g L) (c.chart.val x)) ∧
        ∀ z ∈ chartDomain X ((O : Set X.space) ∩ D.openComplement) c.chart,
          (∀ i ∈ K, z i ≠ 0) → ∀ L,
            a.val.val c.chart z (fun j => frame K (L j) z) = g L z := by
  obtain ⟨O,hOV,hxO,hOc,b,hb,_⟩ := logarithmic_local_free_basis D V p a x hx c
  let g (L : Fin p → Fin X.dimension) (z : Coordinates X) : ℂ :=
    ∑ J : LocalFormIndex X p, zeroFormValue (b J) c.chart z *
      ((∏ i : Fin p, inactiveScale c K (J.val i) z) * Matrix.det (fun i j => normal (L j) (J.val i)))
  refine ⟨O,hOV,hxO,hOc,g,?_,?_⟩
  · intro L
    apply Finset.univ.analyticAt_fun_sum
    intro J _
    have hdom := HolomorphicChartRealization.value_mem c.chart hxO c.contains
    let M : Alt X 0 →L[ℂ] ℂ := ContinuousAlternatingMap.apply ℂ (Coordinates X) ℂ Fin.elim0
    have hval : AnalyticAt ℂ (zeroFormValue (b J) c.chart) (c.chart.val x) :=
      (M.analyticAt ((b J).val c.chart (c.chart.val x))).comp
        (f := (b J).val c.chart) ((b J).property.2 c.chart _ hdom)
    have hprod := Finset.univ.analyticAt_fun_prod (fun i : Fin p => fun _ =>
      inactiveScale_analytic c K (hreg (J.val i)))
    exact hval.mul (hprod.mul analyticAt_const)
  · intro z hz hnormal L
    rw [hb z hz]
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, g, basis_value c K _ _ hK z hnormal]

#print axioms extends_coefficients

end CodexAIGC.LogarithmicFrameRegularCoefficients
