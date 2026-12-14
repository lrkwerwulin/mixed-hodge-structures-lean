import CodexAIGCSmoothSingularMapCochains
import CodexAIGCContinuousSingularCochainPresheaf

/-! Naturality of the actual smooth-chain inclusion and its real linear dual.
No smoothing theorem or quasi-isomorphism is part of this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Simplicial
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ContinuousSingular
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)

lemma smoothSingularChainComparison_naturality
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothSingularChainMap I J f hf ≫ smoothSingularChainComparison J =
      smoothSingularChainComparison I ≫
        (continuousChainFunctor ℝ).map (TopCat.ofHom ⟨f, hf.continuous⟩) := by
  let C := (SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ ℝ)
  change C.map (smoothSingularMap I J f hf) ≫ C.map (smoothSingularInclusion J) =
    C.map (smoothSingularInclusion I) ≫
      C.map (TopCat.toSSet.map (TopCat.ofHom ⟨f, hf.continuous⟩))
  rw [← C.map_comp, ← C.map_comp, smoothSingularMap_inclusion]

lemma smoothSingularCochainRestriction_naturality
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    dualChainMap ((continuousChainFunctor ℝ).map (TopCat.ofHom ⟨f, hf.continuous⟩)) ≫
        smoothSingularCochainRestriction I =
      smoothSingularCochainRestriction J ≫ smoothSingularCochainPullback I J f hf := by
  have h := congrArg (fun g => dualChainMap g)
    (smoothSingularChainComparison_naturality I J f hf)
  simpa only [dualChainMap_comp, smoothSingularCochainRestriction,
    smoothSingularCochainPullback] using h.symm
end CodexAIGC.MixedHodge.SmoothSingular
