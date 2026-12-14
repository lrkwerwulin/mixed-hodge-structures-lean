import CodexAIGCSmoothSingularIntegrationCochainMap
import CodexAIGCSmoothSingularDeRhamZeroComparison

/-! The all-degree integration map has exactly the previously verified
point-integration component in degree zero, hence induces that same
canonical zeroth cohomology isomorphism. -/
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
lemma smoothSingularCubeIntegral_zero
    (σ : (smoothSingularSet (M := M) I).obj (op (SimplexCategory.mk 0))) :
    smoothSingularCubeIntegral σ = smoothSingularZeroIntegral σ := by
  apply LinearMap.ext
  intro α
  let s := chosenSimplexExtension σ
  rw [smoothSingularCubeIntegral_extension σ s (chosenSimplexExtension_spec σ),
    s.cubeIntegral_zero]
  exact (congrArg (fun L => L α)
    (smoothSingularZeroIntegral_extension σ s (chosenSimplexExtension_spec σ))).symm

lemma integrationCochainMap_zero :
    (integrationCochainMap (M := M) I).f 0 = zeroIntegrationCochain I := by
  change ModuleCat.ofHom (simplexCochainLinear (smoothSingularSet (M := M) I) 0
    (fun σ => smoothSingularCubeIntegral σ)) = _
  unfold zeroIntegrationCochain zeroIntegrationLinear
  exact congrArg (fun L => ModuleCat.ofHom
    (simplexCochainLinear (smoothSingularSet (M := M) I) 0 L))
      (funext (smoothSingularCubeIntegral_zero I))

lemma integrationCochainMap_cycles_zero :
    HomologicalComplex.cyclesMap (integrationCochainMap (M := M) I) 0 =
      zeroIntegrationNativeCyclesMap I := by
  apply (cancel_mono ((smoothSingularCochainComplex (M := M) I).iCycles 0)).1
  rw [HomologicalComplex.cyclesMap_i, integrationCochainMap_zero,
    zeroIntegrationNativeCyclesMap_inclusion]

lemma integrationCochainMap_homology_zero :
    HomologicalComplex.homologyMap (integrationCochainMap (M := M) I) 0 =
      zeroIntegrationHomologyMap I := by
  apply (cancel_epi ((manifoldDeRhamComplex (M := M) I).homologyπ 0)).1
  rw [HomologicalComplex.homologyπ_naturality, integrationCochainMap_cycles_zero,
    zeroIntegrationHomologyMap_projection]

instance integrationCochainMap_homology_zero_isIso :
    IsIso (HomologicalComplex.homologyMap (integrationCochainMap (M := M) I) 0) := by
  rw [integrationCochainMap_homology_zero]
  infer_instance

end CodexAIGC.MixedHodge.SmoothSingular
