import CodexAIGCSmoothSingularIntegrationCochainMap
import CodexAIGCExtendedSimplexCubicalOneIntegral
import CodexAIGCSmoothSingularIntegrationLowDegrees

/-! The actual all-degree integration map has the same first component
as the previously verified neighborhood interval integral. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeSingularCochains ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

omit [I.Boundaryless] in
lemma smoothSingularCubeIntegral_one
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 1))) :
    smoothSingularCubeIntegral σ = smoothSingularOneIntegral σ := by
  apply LinearMap.ext
  intro α
  let s := chosenOneSimplexExtension σ
  rw [smoothSingularCubeIntegral_extension σ s (chosenOneSimplexExtension_spec σ),
    s.cubeIntegral_one]
  exact (smoothSingularOneIntegral_extension σ s (chosenOneSimplexExtension_spec σ) α).symm

lemma integrationCochainMap_one :
    (integrationCochainMap (M := M) I).f 1 = oneIntegrationCochain I := by
  change ModuleCat.ofHom (simplexCochainLinear (smoothSingularSet (M := M) I) 1
    (fun σ => smoothSingularCubeIntegral σ)) = _
  unfold oneIntegrationCochain oneIntegrationLinear
  exact congrArg (fun L => ModuleCat.ofHom
    (simplexCochainLinear (smoothSingularSet (M := M) I) 1 L))
      (funext (smoothSingularCubeIntegral_one I))

end CodexAIGC.MixedHodge.SmoothSingular
