import CodexAIGCManifoldPullbackChartDictionary

/-! Exterior derivative commutes with genuine smooth manifold pullback,
by the actual local pullback theorem on open coordinate domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open Set
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exteriorDerivativeOn_formRestriction {U V : Set E}
    (hU : IsOpen U) (hV : UniqueDiffOn ℝ V) (hUV : U ⊆ V)
    (n : ℕ) (q : FormOn E V n) :
    exteriorDerivativeOn hU.uniqueDiffOn n (formRestriction hUV n q) =
      formRestriction hUV (n+1) (exteriorDerivativeOn hV n q) := by
  have h := LinearMap.congr_fun
    (exteriorDerivativeOn_comp_pullbackOn hU hV id contDiffOn_id
      (fun _ hx => hUV hx) n) q
  rw [←formRestriction_eq_pullbackOn hU.uniqueDiffOn hUV n,
    ←formRestriction_eq_pullbackOn hU.uniqueDiffOn hUV (n+1)] at h
  exact h

end CodexAIGC.MixedHodge.LocalDifferentialForms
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

theorem exteriorDerivative_pullback {n : ℕ} (f : M → N)
    (hf : ContMDiff I J ∞ f) (α : SmoothForm (M := N) J n) :
    exteriorDerivative I (pullback I J f hf α) =
      pullback I J f hf (exteriorDerivative J α) := by
  apply chartRestriction_family_injective I J f
  intro x₀
  let U := pullbackChartDomain I J f x₀ (f x₀)
  have hU := pullbackChartDomain_isOpen I J f hf x₀ (f x₀)
  have hV : UniqueDiffOn ℝ (extChartAt J (f x₀)).target :=
    (isOpen_extChartAt_target (I := J) (f x₀)).uniqueDiffOn
  have hU' : U ⊆ (extChartAt I x₀).target := inter_subset_left
  have hrest := exteriorDerivativeOn_formRestriction hU
    (isOpen_extChartAt_target (I := I) x₀).uniqueDiffOn hU' n
    (chartForm I (pullback I J f hf α) x₀)
  have hpb := LinearMap.congr_fun
    (exteriorDerivativeOn_comp_pullbackOn hU hV
      (pullbackChartMap I J f x₀ (f x₀))
      (pullbackChartMap_contDiffOn I J f hf x₀ (f x₀))
      (pullbackChartMap_mapsTo I J f x₀ (f x₀)) n)
    (chartForm J α (f x₀))
  rw [chartForm_exteriorDerivative I,
    chartForm_pullback_restriction I J f hf (exteriorDerivative J α) x₀ (f x₀),
    chartForm_exteriorDerivative J]
  exact hrest.symm.trans ((congrArg (exteriorDerivativeOn hU.uniqueDiffOn n)
    (chartForm_pullback_restriction I J f hf α x₀ (f x₀))).trans hpb)

def pullbackLinear (n : ℕ) (f : M → N) (hf : ContMDiff I J ∞ f) :
    SmoothForm (M := N) J n →ₗ[ℝ] SmoothForm (M := M) I n where
  toFun := pullback I J f hf
  map_add' α β := by
    apply smoothForm_ext
    intro x
    exact congrFun (pullbackValues_add I J f α β) x
  map_smul' c α := by
    apply smoothForm_ext
    intro x
    exact congrFun (pullbackValues_smul I J f c α) x

theorem exteriorDerivativeLinear_comp_pullbackLinear (n : ℕ) (f : M → N)
    (hf : ContMDiff I J ∞ f) :
    (exteriorDerivativeLinear I n).comp (pullbackLinear I J n f hf) =
      (pullbackLinear I J (n+1) f hf).comp (exteriorDerivativeLinear J n) := by
  apply LinearMap.ext
  intro α
  exact exteriorDerivative_pullback I J f hf α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
