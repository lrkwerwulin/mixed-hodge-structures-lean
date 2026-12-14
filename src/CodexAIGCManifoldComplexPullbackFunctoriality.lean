import CodexAIGCManifoldComplexPullbackNaturality

/-! Actual identity and composition laws for complex-valued pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N P Q T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [TopologicalSpace Q] [TopologicalSpace T] [ChartedSpace Q T]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  (K : ModelWithCorners ℝ P Q)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [IsManifold K ∞ T]
  [I.Boundaryless] [J.Boundaryless]

omit [IsManifold J ∞ N] [IsManifold K ∞ T] [J.Boundaryless] in
theorem complexPullback_id {n : ℕ} (α : SmoothComplexForm (M := M) I n) :
    complexPullback I I id contMDiff_id α = α := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [complexPullback_apply,mfderiv_id]
  rfl

theorem complexPullback_comp {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) (α : SmoothComplexForm (M := T) K n) :
    complexPullback I K (g ∘ f) (hg.comp hf) α =
      complexPullback I J f hf (complexPullback J K g hg α) := by
  apply ContMDiffSection.ext
  intro x
  ext v
  rw [complexPullback_apply,complexPullback_apply,complexPullback_apply]
  have hd := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  rw [hd]
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
