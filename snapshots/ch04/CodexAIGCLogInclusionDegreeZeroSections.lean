import CodexAIGCLogarithmicEulerDegreeZeroCoordinate
import CodexAIGCLogarithmicFrameRegularCoefficients
import CodexAIGCLogInclusionCoordinateNeighborhood
import CodexAIGCPuncturedPolydiskDegreeZeroExtension
import CodexAIGCRegularLogarithmicPole
import CodexAIGCLogInclusionZeroTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.LogInclusionDegreeZeroSections

open MixedHodge.PetersSteenbrink.Ch04 CoordinateDivisionCoefficients
  LogarithmicCoordinateFrame LogarithmicEulerDegreeZeroCoordinate

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

set_option maxHeartbeats 1000000 in
/-- A genuine punctured zero-form whose derivative is logarithmic
restricts to a regular zero-form in a neighborhood of each point. -/
theorem locally_regular (V : Opens X.space) (x : X.space) (hx : x ∈ V)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) 0)
    (b : LogarithmicForm D V 1)
    (hb : b.val = formDerivative X ((V : Set X.space) ∩ D.openComplement) 0 a) :
    ∃ (W : Opens X.space) (_ : x ∈ W) (hWV : W ≤ V) (u : HolomorphicForm X W 0),
      formRestrict X (inter_subset_inter_left (D.openComplement : Set X.space) hWV) 0 a =
        formRestrict X inter_subset_left 0 u := by
  classical
  let c := Classical.choice (D.adapted x)
  let K := Finset.univ.filter (fun i : Fin X.dimension => i.val < c.branches ∧ c.chart.val x i = 0)
  have hK (i : Fin X.dimension) : i ∈ K ↔ i.val < c.branches ∧ c.chart.val x i = 0 := by
    simp only [K,Finset.mem_filter,Finset.mem_univ,true_and]
  have hK₁ (i : Fin X.dimension) (hi : i ∈ K) := ((hK i).1 hi).1
  have hK₀ (i : Fin X.dimension) (hi : i ∈ K) := ((hK i).1 hi).2
  have hN (i : Fin X.dimension) (hi : i.val < c.branches) (hni : i ∉ K) : c.chart.val x i ≠ 0 :=
    fun h => hni ((hK i).2 ⟨hi,h⟩)
  obtain ⟨U,hUV,hxU,hU,g,hg,heq⟩ :=
    LogarithmicFrameRegularCoefficients.extends_coefficients c K b hx hK₁ hN
  have hnear : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ L, AnalyticAt ℂ (g L) z :=
    eventually_all.2 (fun L => (hg L).eventually_analyticAt)
  obtain ⟨Q,hgQ,hQ,hxQ⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨W,r,hWU,hxW,hW,hr,hBQ,hWB,hWpun⟩ :=
    LogInclusionCoordinateNeighborhood.neighborhoods D c U hxU Q hQ hxQ K hK
  let B := ball (c.chart.val x) r
  let S := B ∩ {z | ∀ i ∈ K, z i ≠ 0}
  let a₀ := a.val c.chart
  have hWU' : (W : Set X.space) ∩ D.openComplement ⊆
      (U : Set X.space) ∩ D.openComplement := inter_subset_inter_left _ hWU
  have hWV : W ≤ V := hWU.trans hUV
  have hWV' : (W : Set X.space) ∩ D.openComplement ⊆
      (V : Set X.space) ∩ D.openComplement := inter_subset_inter_left _ hWV
  have hVdom {z : Coordinates X} (hz : z ∈ S) :
      z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart := by
    have h : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart := hWpun.symm ▸ hz
    exact ⟨h.1,interior_mono hWV' h.2⟩
  have hUdom {z : Coordinates X} (hz : z ∈ S) :
      z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart := by
    have h : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart := hWpun.symm ▸ hz
    exact ⟨h.1,interior_mono hWU' h.2⟩
  have hs : AnalyticOnNhd ℂ (scalar a₀) S := fun z hz =>
    scalar_analytic (a.property.2 c.chart z (hVdom hz))
  have hderiv (i : Fin X.dimension) (hi : i ∈ K) :
      ∃ G : Coordinates X → ℂ, AnalyticOnNhd ℂ G B ∧
        EqOn (fun z => z i * fderiv ℂ (scalar a₀) z (normal i)) G S := by
    let L : Fin 1 → Fin X.dimension := fun _ => i
    refine ⟨g L,fun z hz => hgQ z (hBQ hz) L,?_⟩
    intro z hz
    have hzV := hVdom hz
    have hval := congrArg
      (fun t : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) 1 => t.val c.chart z) hb
    change b.val.val c.chart z = (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
      then extDeriv a₀ z else 0) at hval
    rw [if_pos hzV] at hval
    have he := heq z (hUdom hz) hz.2 L
    rw [hval] at he
    exact (exterior_frame K i hi (a.property.2 c.chart z hzV)).symm.trans he
  obtain ⟨F,hF,heF⟩ := PuncturedDiscEulerDegreeZero.extends_polydisk
    (c.chart.val x) K hK₀ hr hs hderiv
  have hform : AnalyticOnNhd ℂ (form F) (chartDomain X W c.chart) := by
    rw [hWB]
    exact fun z hz => form_analytic (hF z hz)
  let u := HolomorphicChartRealization.form c.chart hW (form F) hform
  refine ⟨W,hxW,hWV,u,?_⟩
  let W' := W ⊓ D.openComplement
  have hW' : (W' : Set X.space) ⊆ c.chart.val.source := fun y hy => hW hy.1
  apply HolomorphicChartRealization.ext_on_chart (V := W') c.chart hW'
  intro z hz
  have hzW : z ∈ chartDomain X W c.chart := ⟨hz.1,interior_mono inter_subset_left hz.2⟩
  have hu := HolomorphicChartRealization.value c.chart hW (form F) hform z hzW
  change (if z ∈ chartDomain X W' c.chart then a₀ z else 0) =
    (if z ∈ chartDomain X W' c.chart then u.val c.chart z else 0)
  simp only [if_pos hz]
  have hscalar := heF (hWpun ▸ hz)
  have hforms := congrArg (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ
    (Coordinates X) ℂ (Fin 0)) hscalar
  change form (scalar a₀) z = form F z at hforms
  rw [form_scalar] at hforms
  exact hforms.trans hu.symm

/-- Degree zero of the original quotient has local logarithmic lifts
without a primitive term. -/
theorem local_lift (V : Opens X.space) (x : X.space) (hx : x ∈ V)
    (a : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) 0)
    (b : LogarithmicForm D V 1)
    (hb : b.val = formDerivative X ((V : Set X.space) ∩ D.openComplement) 0 a) :
    ∃ (W : Opens X.space) (_ : x ∈ W) (hWV : W ≤ V) (u : LogarithmicForm D W 0),
      formRestrict X (inter_subset_inter_left (D.openComplement : Set X.space) hWV) 0 a = u.val := by
  obtain ⟨W,hxW,hWV,u,hu⟩ := locally_regular D V x hx a b hb
  exact ⟨W,hxW,hWV,⟨formRestrict X inter_subset_left 0 u,RegularLogarithmicPole.logarithmic D W 0 u⟩,hu⟩

/-- The degree-zero local lift for the original Chapter 4 inclusion complex. -/
theorem localLift_zero : LogInclusionNonnegative.LocalLiftAt D 0 :=
  LogInclusionZeroTransport.localLift_zero D (local_lift D)

#print axioms locally_regular
#print axioms local_lift
#print axioms localLift_zero

end CodexAIGC.LogInclusionDegreeZeroSections
