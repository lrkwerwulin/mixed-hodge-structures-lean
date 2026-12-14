import CodexAIGCManifoldComplexPullback

/-! The genuine complex-valued global derivative commutes with actual
smooth manifold pullback, derived through both real components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

theorem complexExteriorDerivative_pullback {n : ℕ} (f : M → N)
    (hf : ContMDiff I J ∞ f) (α : SmoothComplexForm (M := N) J n) :
    complexExteriorDerivative I (complexPullback I J f hf α) =
      complexPullback I J f hf (complexExteriorDerivative J α) := by
  apply (complexFormPartsEquiv I (n+1)).injective
  change complexFormParts I (n+1) _ = complexFormParts I (n+1) _
  rw [complexExteriorDerivative_parts,complexPullback_parts,
    complexPullback_parts,complexExteriorDerivative_parts]
  apply Prod.ext
  · exact exteriorDerivative_pullback I J f hf _
  · exact exteriorDerivative_pullback I J f hf _

theorem complexExteriorDerivativeLinear_comp_pullbackLinear (n : ℕ) (f : M → N)
    (hf : ContMDiff I J ∞ f) :
    (complexExteriorDerivativeLinear I n).comp (complexPullbackLinear I J n f hf) =
      (complexPullbackLinear I J (n+1) f hf).comp (complexExteriorDerivativeLinear J n) := by
  apply LinearMap.ext
  intro α
  exact complexExteriorDerivative_pullback I J f hf α

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
