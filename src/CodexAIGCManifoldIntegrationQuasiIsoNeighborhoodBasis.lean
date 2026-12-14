import CodexAIGCManifoldChartBallIntegrationQuasiIso

/-! Actual integral quasi-isomorphism neighborhoods form a neighborhood
basis, so the local comparison is available inside every prescribed open. -/
noncomputable section
open scoped Manifold ContDiff Topology
open CategoryTheory HomologicalComplex TopologicalSpace Metric Set
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem exists_manifoldChartBallSource_subset (x₀ : M) (V : Opens M) (hx : x₀ ∈ V) :
    ∃ r > 0, ball (extChartAt I x₀ x₀) r ⊆ (extChartAt I x₀).target ∧
      manifoldChartBallSource I x₀ r ≤ V := by
  let e := extChartAt I x₀
  have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (V : Set M)) :=
    (continuousOn_extChartAt_symm (I := I) x₀).isOpen_inter_preimage
      (isOpen_extChartAt_target (I := I) x₀) V.isOpen
  have hcenter : e x₀ ∈ e.target ∩ e.symm ⁻¹' (V : Set M) := by
    refine ⟨mem_extChartAt_target x₀,?_⟩
    change e.symm (e x₀) ∈ V
    rw [e.left_inv (mem_extChartAt_source x₀)]
    exact hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen _ hcenter
  refine ⟨r,hr,fun z hz => (hball hz).1,?_⟩
  intro x hxU
  have hv := (hball hxU.2).2
  change e.symm (e x) ∈ V at hv
  rw [e.left_inv hxU.1] at hv
  exact hv

theorem exists_manifoldIntegration_quasiIso_subneighborhood
    (x₀ : M) (V : Opens M) (hx : x₀ ∈ V) :
    ∃ U : Opens M, x₀ ∈ U ∧ U ≤ V ∧
      QuasiIso (integrationCochainMap (M := U) I) := by
  obtain ⟨r,hr,hball,hUV⟩ := exists_manifoldChartBallSource_subset I x₀ V hx
  exact ⟨manifoldChartBallSource I x₀ r,manifoldChartBallSource_center I x₀ hr,hUV,
    manifoldChartBallIntegration_quasiIso I x₀ r hr hball⟩

end CodexAIGC.MixedHodge.SmoothSingular
