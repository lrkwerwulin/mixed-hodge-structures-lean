import CodexAIGCManifoldPullbackExteriorDerivative

/-! Identity and composition for genuine smooth manifold pullback. -/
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
  [I.Boundaryless] [J.Boundaryless] [K.Boundaryless]

omit [IsManifold J ∞ N] [IsManifold K ∞ T] [J.Boundaryless] [K.Boundaryless] in
theorem pullback_id {n : ℕ} (α : SmoothForm (M := M) I n) :
    pullback I I id contMDiff_id α = α := by
  apply smoothForm_ext
  intro x
  ext v
  change α x (fun i => mfderiv I I id x (v i)) = α x v
  rw [mfderiv_id]
  rfl

omit [K.Boundaryless] in
theorem pullback_comp {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (g : N → T) (hg : ContMDiff J K ∞ g) (α : SmoothForm (M := T) K n) :
    pullback I K (g ∘ f) (hg.comp hf) α =
      pullback I J f hf (pullback J K g hg α) := by
  apply smoothForm_ext
  intro x
  ext v
  have hd := mfderiv_comp x (hg.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  change α (g (f x)) (fun i => mfderiv I K (g ∘ f) x (v i)) =
    α (g (f x)) (fun i => mfderiv J K g (f x) (mfderiv I J f x (v i)))
  rw [hd]
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
