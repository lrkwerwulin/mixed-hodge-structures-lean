import CodexAIGCManifoldOpenFormRestriction

/-! The inherited charts on opens give the canonical tangent dictionary
for genuine inclusion pullbacks. Only the boundaryless real case is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Topology
open TopologicalSpace
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
universe u
variable {E H M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openInclusion_extChartAt {U V : Opens M} (h : U ≤ V) (x y : U) :
    extChartAt I (Opens.inclusion h x) (Opens.inclusion h y) = extChartAt I x y := rfl

omit [IsManifold I ∞ M] [I.Boundaryless] in
theorem openInclusion_writtenInExtChartAt {U V : Opens M} (h : U ≤ V) (x : U)
    {z : E} (hz : z ∈ (extChartAt I x).target) :
    writtenInExtChartAt I I x (Opens.inclusion h) z = z := by
  change extChartAt I (Opens.inclusion h x)
    (Opens.inclusion h ((extChartAt I x).symm z)) = z
  rw [openInclusion_extChartAt]
  exact (extChartAt I x).right_inv hz

omit [IsManifold I ∞ M] in
theorem openInclusion_mfderiv_apply {U V : Opens M} (h : U ≤ V) (x : U)
    (v : TangentSpace I x) : mfderiv I I (Opens.inclusion h) x v = v := by
  rw [((contMDiff_inclusion (I := I) (n := ∞) h).mdifferentiableAt (by simp)).mfderiv]
  have heq : writtenInExtChartAt I I x (Opens.inclusion h) =ᶠ[𝓝 (extChartAt I x x)] id := by
    filter_upwards [(isOpen_extChartAt_target (I := I) x).mem_nhds
      (mem_extChartAt_target x)] with z hz
    exact openInclusion_writtenInExtChartAt I h x hz
  rw [heq.fderivWithin_eq_of_nhds]
  simp only [I.range_eq_univ,fderivWithin_univ,fderiv_id]
  rfl

theorem openFormRestriction_pointValue {U V : Opens M} (h : U ≤ V) (n : ℕ)
    (α : SmoothForm (M := V) I n) (x : U) (v : Fin n → TangentSpace I x) :
    openFormRestriction I h n α x v = α (Opens.inclusion h x) v := by
  rw [openFormRestriction_apply]
  congr 1
  funext i
  exact openInclusion_mfderiv_apply I h x (v i)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
