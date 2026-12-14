import CodexAIGCLogInclusionAssembly
import CodexAIGCLogarithmicFrameFillPolydisk
import CodexAIGCLogarithmicFrameReassembly
import CodexAIGCLogarithmicExpressionSections
import CodexAIGCLogarithmicFrameRegularCoefficients
import CodexAIGCLogInclusionCoordinateNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric Set TopologicalSpace
open scoped Topology

namespace CodexAIGC.LogInclusionPositiveSections

open HomologicalComplex MixedHodge.PetersSteenbrink.Ch04
open LogarithmicCoordinateFrame LogarithmicCoordinateConeFormula
open AlternatingCoordinateExpansion (SortedIndex)

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)

set_option maxHeartbeats 1600000 in
/-- The positive-degree local lifts are genuine punctured primitives
and sections in the original logarithmic submodule. -/
theorem lifts : LogInclusionAssembly.PositiveLocalLifts D := by
  classical
  intro p V x hx a b hb
  let c := Classical.choice (D.adapted x)
  let K := Finset.univ.filter (fun i : Fin X.dimension => i.val < c.branches ∧ c.chart.val x i = 0)
  have hK (i : Fin X.dimension) : i ∈ K ↔ i.val < c.branches ∧ c.chart.val x i = 0 := by
    simp only [K,Finset.mem_filter,Finset.mem_univ,true_and]
  have hK₁ (i : Fin X.dimension) (hi : i ∈ K) := ((hK i).1 hi).1
  have hK₀ (i : Fin X.dimension) (hi : i ∈ K) := ((hK i).1 hi).2
  have hN (i : Fin X.dimension) (hi : i.val < c.branches) (hni : i ∉ K) : c.chart.val x i ≠ 0 :=
    fun h => hni ((hK i).2 ⟨hi,h⟩)
  obtain ⟨U,hUV,hxU,_,g,hg,heq⟩ :=
    LogarithmicFrameRegularCoefficients.extends_coefficients c K b hx hK₁ hN
  have hnear : ∀ᶠ z in 𝓝 (c.chart.val x), ∀ L, AnalyticAt ℂ (g L) z :=
    eventually_all.2 (fun L => (hg L).eventually_analyticAt)
  obtain ⟨Q,hgQ,hQ,hxQ⟩ := _root_.eventually_nhds_iff.1 hnear
  obtain ⟨W,r,hWU,hxW,hW,hr,hBQ,hWB,hWpun⟩ :=
    LogInclusionCoordinateNeighborhood.neighborhoods D c U hxU Q hQ hxQ K hK
  let B := ball (c.chart.val x) r
  let S := B ∩ {z | ∀ i ∈ K, z i ≠ 0}
  let a₀ := a.val c.chart
  have hWV : W ≤ V := hWU.trans hUV
  have hUV' : (U : Set X.space) ∩ D.openComplement ⊆ (V : Set X.space) ∩ D.openComplement :=
    inter_subset_inter_left _ hUV
  have hWU' : (W : Set X.space) ∩ D.openComplement ⊆ (U : Set X.space) ∩ D.openComplement :=
    inter_subset_inter_left _ hWU
  have hUdom {z : Coordinates X} (hz : z ∈ S) :
      z ∈ chartDomain X ((U : Set X.space) ∩ D.openComplement) c.chart := by
    have h : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart := hWpun.symm ▸ hz
    exact ⟨h.1,interior_mono hWU' h.2⟩
  have hVdom {z : Coordinates X} (hz : z ∈ S) :
      z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart :=
    ⟨(hUdom hz).1,interior_mono hUV' (hUdom hz).2⟩
  have ha₀ : AnalyticOnNhd ℂ a₀ S := fun z hz => a.property.2 c.chart z (hVdom hz)
  have hDeriv (L : Fin (p+2) → Fin X.dimension) : ∃ G : Coordinates X → ℂ,
      AnalyticOnNhd ℂ G B ∧ EqOn (coefficient K (extDeriv a₀) L) G S := by
    refine ⟨g L,fun z hz => hgQ z (hBQ hz) L,?_⟩
    intro z hz
    have hzV := hVdom hz
    have hval := congrArg
      (fun t : HolomorphicForm X ((V : Set X.space) ∩ D.openComplement) (p+2) => t.val c.chart z) hb
    change b.val.val c.chart z = (if z ∈ chartDomain X ((V : Set X.space) ∩ D.openComplement) c.chart
      then extDeriv a₀ z else 0) at hval
    rw [if_pos hzV] at hval
    have he := heq z (hUdom hz) hz.2 L
    rw [hval] at he
    exact he
  obtain ⟨v,hv,hRem⟩ := LogarithmicFrameFillPolydisk.on_ball (c.chart.val x) K hK₀ hr a₀ ha₀ hDeriv
  let rem (z : Coordinates X) := a₀ z - extDeriv v z
  have hRem' (J : SortedIndex X.dimension (p+1)) : ∃ f : Coordinates X → ℂ,
      AnalyticOnNhd ℂ f B ∧ EqOn (coefficient K rem J.val) f S := hRem J.val
  choose f hf hRemVal using hRem'
  have hRemAt (J : SortedIndex X.dimension (p+1)) : AnalyticAt ℂ (f J) (c.chart.val x) :=
    hf J _ (mem_ball_self hr)
  have hRemNear : ∀ᶠ z in 𝓝 (c.chart.val x), (∀ i ∈ K, z i ≠ 0) → ∀ J : SortedIndex X.dimension (p+1),
      rem z (fun j => frame K (J.val j) z) = f J z := by
    filter_upwards [ball_mem_nhds (c.chart.val x) hr] with z hz hn J
    exact hRemVal J ⟨hz,hn⟩
  obtain ⟨T,hTW,hxT,hT,e,hE⟩ :=
    LogarithmicFrameReassembly.exists_expression c K W hxW hK₁ rem f hRemAt hRemNear
  let T' := T ⊓ D.openComplement
  have hT' : (T' : Set X.space) ⊆ c.chart.val.source := fun y hy => hT hy.1
  have hTW' : (T' : Set X.space) ⊆ (W ⊓ D.openComplement : Opens X.space) :=
    inter_subset_inter_left _ hTW
  have hTdom {z : Coordinates X} (hz : z ∈ chartDomain X T' c.chart) : z ∈ S := by
    have hm : z ∈ chartDomain X (W ⊓ D.openComplement : Opens X.space) c.chart :=
      ⟨hz.1,interior_mono hTW' hz.2⟩
    simpa only [S, B, hWpun] using hm
  have hvT : AnalyticOnNhd ℂ v (chartDomain X T' c.chart) := fun z hz => hv z (hTdom hz)
  let v' := HolomorphicChartRealization.form c.chart hT' v hvT
  let u' := LogarithmicExpressionSections.sectionValue c hT e
  refine ⟨T,hxT,hTW.trans hWV,v',u',?_⟩
  apply HolomorphicChartRealization.ext_on_chart (V := T') c.chart hT'
  intro z hz
  have hzT : z ∈ chartDomain X T c.chart :=
    ⟨hz.1,interior_mono inter_subset_left hz.2⟩
  have hd := HolomorphicChartRealization.derivative_value c.chart hT' v hvT z hz
  have hu := LogarithmicExpressionSections.evaluate c hT e z hz
  change (if z ∈ chartDomain X T' c.chart then a₀ z else 0) -
    (formDerivative X T' p v').val c.chart z = u'.val.val c.chart z
  rw [if_pos hz, hd, hu]
  exact (hE z hzT (hTdom hz).2).symm

/-- Proposition 4.3's map, with its existing definition and all original hypotheses. -/
theorem quasiIso : QuasiIso (logInclusion D) :=
  LogInclusionAssembly.quasiIso D (lifts D)

#print axioms lifts
#print axioms quasiIso

end CodexAIGC.LogInclusionPositiveSections
