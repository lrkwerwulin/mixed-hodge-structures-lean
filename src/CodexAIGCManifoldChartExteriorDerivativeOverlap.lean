import CodexAIGCManifoldChartFormPullback

/-! Actual chart exterior derivatives satisfy the transition-pullback
overlap identity. The identity follows from actual chart-form equality
and the verified local exterior-derivative chain rule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
open LocalDifferentialForms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def chartExteriorDerivative {n : ℕ} (α : SmoothForm (M := M) I n) (x₀ : M) :
    FormOn E (extChartAt I x₀).target (n+1) :=
  exteriorDerivativeOn (isOpen_extChartAt_target x₀).uniqueDiffOn n (chartForm I α x₀)

theorem chartExteriorDerivative_overlap {n : ℕ}
    (α : SmoothForm (M := M) I n) (x₀ y₀ : M) :
    formRestriction (inter_subset_left : chartOverlapDomain I x₀ y₀ ⊆
      (extChartAt I y₀).target) (n+1) (chartExteriorDerivative I α y₀) =
    pullbackOn (chartOverlapDomain_isOpen I x₀ y₀).uniqueDiffOn
      (chartTransition I x₀ y₀) (chartTransition_contDiffOn I x₀ y₀)
      (chartTransition_mapsTo I x₀ y₀) (n+1) (chartExteriorDerivative I α x₀) := by
  let U := chartOverlapDomain I x₀ y₀
  have hU : IsOpen U := chartOverlapDomain_isOpen I x₀ y₀
  have hY : UniqueDiffOn ℝ (extChartAt I y₀).target :=
    (isOpen_extChartAt_target y₀).uniqueDiffOn
  have hX : UniqueDiffOn ℝ (extChartAt I x₀).target :=
    (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hres := exteriorDerivativeOn_comp_pullbackOn hU hY id contDiffOn_id
    (fun _ hz => hz.1) n
  rw [←formRestriction_eq_pullbackOn hU.uniqueDiffOn inter_subset_left n,
    ←formRestriction_eq_pullbackOn hU.uniqueDiffOn inter_subset_left (n+1)] at hres
  have hpb := exteriorDerivativeOn_comp_pullbackOn hU hX
    (chartTransition I x₀ y₀) (chartTransition_contDiffOn I x₀ y₀)
    (chartTransition_mapsTo I x₀ y₀) n
  have h := chartForm_overlap_pullback I α x₀ y₀
  have h₁ := LinearMap.congr_fun hres (chartForm I α y₀)
  have h₂ := LinearMap.congr_fun hpb (chartForm I α x₀)
  exact h₁.symm.trans ((congrArg (exteriorDerivativeOn hU.uniqueDiffOn n) h).trans h₂)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
