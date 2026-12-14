import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Metrizable.Urysohn

/-! Actual local topology of the existing analytic atlas. No triangulation,
finite-CW, or cohomological finiteness field is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open Topology Filter TopologicalSpace

namespace CodexAIGC.AnalyticManifoldLocalTopology
open MixedHodge.PetersSteenbrink.Ch04

theorem normed_stronglyLocallyContractible (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : StronglyLocallyContractibleSpace E := by
  refine StronglyLocallyContractibleSpace.of_bases
    (fun x : E => (Metric.nhds_basis_ball :
      (𝓝 x).HasBasis (fun r : ℝ => 0 < r) (Metric.ball x))) ?_
  intro x r hr
  exact Metric.contractibleSpace_ball hr

theorem charted_stronglyLocallyContractible {H M : Type}
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [StronglyLocallyContractibleSpace H] : StronglyLocallyContractibleSpace M := by
  let e : M → OpenPartialHomeomorph M H := chartAt H
  have hb (x : M) : (𝓝 x).HasBasis
      (fun s : Set H => s ∈ 𝓝 (e x x) ∧ ContractibleSpace s ∧ s ⊆ (e x).target)
      (fun s => (e x).symm '' s) := by
    rw [← (e x).symm_map_nhds_eq (mem_chart_source H x)]
    exact ((contractible_basis (e x x)).hasBasis_self_subset
      (chart_target_mem_nhds H x)).map _
  refine StronglyLocallyContractibleSpace.of_bases hb ?_
  intro x s hs
  exact ((e x).symm.homeomorphOfImageSubsetSource hs.2.2 rfl).contractibleSpace_iff.mp
    hs.2.1

@[reducible] def analyticChartedSpace (X : AnalyticManifold) : ChartedSpace (Coordinates X) X.space where
  atlas := X.atlas
  chartAt x := Classical.choose (X.covers x)
  mem_chart_source x := (Classical.choose_spec (X.covers x)).2
  chart_mem_atlas x := (Classical.choose_spec (X.covers x)).1

theorem analytic_locallyCompact (X : AnalyticManifold) : LocallyCompactSpace X.space := by
  letI := analyticChartedSpace X
  exact ChartedSpace.locallyCompactSpace (Coordinates X) X.space

theorem analytic_metrizable (X : AnalyticManifold) : MetrizableSpace X.space := by
  letI := analytic_locallyCompact X
  infer_instance

theorem analytic_stronglyLocallyContractible (X : AnalyticManifold) :
    StronglyLocallyContractibleSpace X.space := by
  letI := analyticChartedSpace X
  letI := normed_stronglyLocallyContractible (Coordinates X)
  exact charted_stronglyLocallyContractible (H := Coordinates X)

theorem analytic_locallyContractible (X : AnalyticManifold) :
    LocallyContractibleSpace X.space := by
  letI := analytic_stronglyLocallyContractible X
  exact StronglyLocallyContractibleSpace.locallyContractible

end CodexAIGC.AnalyticManifoldLocalTopology

#print axioms CodexAIGC.AnalyticManifoldLocalTopology.normed_stronglyLocallyContractible
#print axioms CodexAIGC.AnalyticManifoldLocalTopology.charted_stronglyLocallyContractible
#print axioms CodexAIGC.AnalyticManifoldLocalTopology.analytic_locallyCompact
#print axioms CodexAIGC.AnalyticManifoldLocalTopology.analytic_metrizable
#print axioms CodexAIGC.AnalyticManifoldLocalTopology.analytic_stronglyLocallyContractible
#print axioms CodexAIGC.AnalyticManifoldLocalTopology.analytic_locallyContractible
