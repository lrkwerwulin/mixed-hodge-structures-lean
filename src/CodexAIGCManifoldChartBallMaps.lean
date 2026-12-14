import CodexAIGCManifoldOpenChartMaps

/-! Every boundaryless manifold point has an actual chart-ball domain.
The coordinate map and inverse are native smooth maps on those opens. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open TopologicalSpace Set Metric
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] in
theorem exists_manifoldChartBall (x₀ : M) :
    ∃ r > 0, ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target :=
  Metric.isOpen_iff.mp (isOpen_extChartAt_target (I := I) x₀) _ (mem_extChartAt_target x₀)

def manifoldChartBall (x₀ : M) (r : ℝ) : Opens E :=
  ⟨ball (extChartAt I x₀ x₀) r,isOpen_ball⟩

def manifoldChartBallSource (x₀ : M) (r : ℝ) : Opens M :=
  ⟨(extChartAt I x₀).source ∩ (extChartAt I x₀) ⁻¹' ball (extChartAt I x₀ x₀) r,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage
      (isOpen_extChartAt_source x₀) isOpen_ball⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem manifoldChartBallSource_center (x₀ : M) {r : ℝ} (hr : 0 < r) :
    x₀ ∈ manifoldChartBallSource I x₀ r :=
  ⟨mem_extChartAt_source x₀,mem_ball_self hr⟩

def manifoldChartBallMap (x₀ : M) (r : ℝ) :
    manifoldChartBallSource I x₀ r → manifoldChartBall I x₀ r :=
  fun x => ⟨extChartAt I x₀ x,x.2.2⟩

def manifoldChartBallInverse (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) :
    manifoldChartBall I x₀ r → manifoldChartBallSource I x₀ r :=
  fun z => ⟨(extChartAt I x₀).symm z,
    (extChartAt I x₀).map_target (hball z.2),by
      change extChartAt I x₀ ((extChartAt I x₀).symm z) ∈ ball (extChartAt I x₀ x₀) r
      rw [(extChartAt I x₀).right_inv (hball z.2)]
      exact z.2⟩

omit [I.Boundaryless] in
theorem manifoldChartBallMap_contMDiff (x₀ : M) (r : ℝ) :
    ContMDiff I 𝓘(ℝ,E) ∞ (manifoldChartBallMap I x₀ r) := by
  apply (ContMDiff.subtypeVal_comp_iff (manifoldChartBall I x₀ r) _).mp
  intro x
  change ContMDiffAt I 𝓘(ℝ,E) ∞
    (fun y : manifoldChartBallSource I x₀ r => extChartAt I x₀ (y : M)) x
  apply contMDiffAt_subtype_iff.mpr
  have hx : (x : M) ∈ (extChartAt I x₀).source := x.2.1
  have hx' : (x : M) ∈ (chartAt H x₀).source := by
    simpa only [extChartAt_source] using hx
  have hn : (chartAt H x₀).source ∈ 𝓝 (x : M) := by
    simpa only [extChartAt_source] using (isOpen_extChartAt_source (I := I) x₀).mem_nhds hx
  exact ((contMDiffOn_extChartAt (I := I) (x := x₀) (n := ∞)) x hx').contMDiffAt hn

theorem manifoldChartBallInverse_contMDiff (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target) :
    ContMDiff 𝓘(ℝ,E) I ∞ (manifoldChartBallInverse I x₀ r hball) := by
  apply (ContMDiff.subtypeVal_comp_iff (manifoldChartBallSource I x₀ r) _).mp
  intro z
  change ContMDiffAt 𝓘(ℝ,E) I ∞
    (fun y : manifoldChartBall I x₀ r => (extChartAt I x₀).symm (y : E)) z
  apply contMDiffAt_subtype_iff.mpr
  exact ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀) z (hball z.2)).contMDiffAt
    ((isOpen_extChartAt_target (I := I) x₀).mem_nhds (hball z.2))

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem manifoldChartBallInverse_left (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (x : manifoldChartBallSource I x₀ r) :
    manifoldChartBallInverse I x₀ r hball (manifoldChartBallMap I x₀ r x) = x :=
  Subtype.ext ((extChartAt I x₀).left_inv x.2.1)

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem manifoldChartBallInverse_right (x₀ : M) (r : ℝ)
    (hball : ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target)
    (z : manifoldChartBall I x₀ r) :
    manifoldChartBallMap I x₀ r (manifoldChartBallInverse I x₀ r hball z) = z :=
  Subtype.ext ((extChartAt I x₀).right_inv (hball z.2))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
