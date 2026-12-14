import CodexAIGCManifoldPullbackSmoothSection

/-! Chart quotient realization of actual global pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N]
  [I.Boundaryless] [J.Boundaryless]

omit [J.Boundaryless] in
theorem chartForm_pullback_restriction {n : ℕ} (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (M := N) J n) (x₀ : M) (y₀ : N) :
    formRestriction (inter_subset_left : pullbackChartDomain I J f x₀ y₀ ⊆
      (extChartAt I x₀).target) n (chartForm I (pullback I J f hf α) x₀) =
    pullbackOn (pullbackChartDomain_isOpen I J f hf x₀ y₀).uniqueDiffOn
      (pullbackChartMap I J f x₀ y₀) (pullbackChartMap_contDiffOn I J f hf x₀ y₀)
      (pullbackChartMap_mapsTo I J f x₀ y₀) n (chartForm J α y₀) := by
  rw [chartForm,chartForm,formRestriction_mk,pullbackOn_mk]
  apply (class_eq_iff _ _).mpr
  intro z hz
  let x := (extChartAt I x₀).symm z
  have hx : x ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz.1
  have hy : f x ∈ (extChartAt J y₀).source := hz.2
  have h := pullbackValues_coordinate I J f hf α x₀ y₀ x hx hy
  change (formTrivialization I n x₀ ⟨x,pullbackValues I J f α x⟩).2 =
    pullbackChartRepresentative I J f hf α x₀ y₀ z
  have he : extChartAt I x₀ x = z := (extChartAt I x₀).right_inv hz.1
  rw [he] at h
  exact h

omit [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless] in
theorem chartRestriction_family_injective {n : ℕ} (f : M → N)
    (α β : SmoothForm (M := M) I n)
    (h : ∀ x₀, formRestriction
      (inter_subset_left : pullbackChartDomain I J f x₀ (f x₀) ⊆
        (extChartAt I x₀).target) n (chartForm I α x₀) =
      formRestriction inter_subset_left n (chartForm I β x₀)) : α = β := by
  apply smoothForm_ext
  intro x
  have hx := mem_extChartAt_source (I := I) x
  have hz := pullbackChartDomain_center I J f x
  have he := congrArg (LocalDifferentialForms.evaluation n (extChartAt I x x) hz) (h x)
  change bundleCoefficients I α x ((extChartAt I x).symm (extChartAt I x x)) =
    bundleCoefficients I β x ((extChartAt I x).symm (extChartAt I x x)) at he
  rw [(extChartAt I x).left_inv hx] at he
  rw [←formValue_reconstruct I α x x hx,←formValue_reconstruct I β x x hx,he]

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
