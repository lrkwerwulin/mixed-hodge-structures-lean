import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.EMetricSpace.Paracompact

/-! Finite-dimensional Hausdorff sigma-compact real manifolds have
metrizable open submanifolds, hence normal and paracompact open domains. -/
noncomputable section
open TopologicalSpace
namespace CodexAIGC.MixedHodge
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]

theorem manifoldOpen_metrizable (I : ModelWithCorners ℝ E H) (U : Opens M) :
    MetrizableSpace U := by
  letI : MetrizableSpace M := Manifold.metrizableSpace I M
  infer_instance

theorem manifoldOpen_normal (I : ModelWithCorners ℝ E H) (U : Opens M) :
    NormalSpace U := by
  letI : MetrizableSpace U := manifoldOpen_metrizable I U
  letI := TopologicalSpace.metrizableSpaceMetric U
  infer_instance

theorem manifoldOpen_paracompact (I : ModelWithCorners ℝ E H) (U : Opens M) :
    ParacompactSpace U := by
  letI : MetrizableSpace U := manifoldOpen_metrizable I U
  letI := TopologicalSpace.metrizableSpaceMetric U
  infer_instance

end CodexAIGC.MixedHodge
