import CodexAIGCManifoldIntegrationQuasiIsoNeighborhoodBasis
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.LocallyContractible

/-! Classical local contractibility is proved from genuine chart-ball
homeomorphisms and convex-ball contraction; it is not an extra manifold input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff Topology
open TopologicalSpace Set Metric Topology
namespace CodexAIGC.MixedHodge.ContinuousSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def manifoldChartBallHomeomorph (x : M) (r : ℝ)
    (hball : ball (extChartAt I x x) r ⊆ (extChartAt I x).target) :
    manifoldChartBallSource I x r ≃ₜ manifoldChartBall I x r where
  toFun := manifoldChartBallMap I x r
  invFun := manifoldChartBallInverse I x r hball
  left_inv := manifoldChartBallInverse_left I x r hball
  right_inv := manifoldChartBallInverse_right I x r hball
  continuous_toFun := (manifoldChartBallMap_contMDiff I x r).continuous
  continuous_invFun := (manifoldChartBallInverse_contMDiff I x r hball).continuous

lemma manifoldChartBallSource_contractible (x : M) (r : ℝ) (hr : 0 < r)
    (hball : ball (extChartAt I x x) r ⊆ (extChartAt I x).target) :
    ContractibleSpace (manifoldChartBallSource I x r) := by
  apply (manifoldChartBallHomeomorph I x r hball).contractibleSpace_iff.mpr
  exact (convex_ball (extChartAt I x x) r).contractibleSpace
    ⟨extChartAt I x x,mem_ball_self hr⟩

include I in
theorem manifold_locallyContractible : LocallyContractibleSpace M := by
  intro x U hU
  obtain ⟨V,hVU,hVopen,hxV⟩ := mem_nhds_iff.mp hU
  let O : Opens M := ⟨V,hVopen⟩
  obtain ⟨r,hr,hball,hsub⟩ :=
    SmoothSingular.exists_manifoldChartBallSource_subset I x O hxV
  let W := manifoldChartBallSource I x r
  have hWU : (W : Set M) ⊆ U := fun y hy => hVU (hsub hy)
  have hxW : x ∈ W := manifoldChartBallSource_center I x hr
  letI : ContractibleSpace W := manifoldChartBallSource_contractible I x r hr hball
  refine ⟨W,hWU,W.isOpen.mem_nhds hxW,?_⟩
  have hn := (id_nullhomotopic W).comp_right
    (ContinuousMap.inclusion hWU)
  exact hn

end CodexAIGC.MixedHodge.ContinuousSingular

