import CodexAIGCSmoothSingularDeRhamZeroComparison
import CodexAIGCSmoothSingularIntegrationNaturality

/-! Naturality of the actual point-integration cohomology comparison,
proved by the canonical cycle inclusions and class projections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory HomologicalComplex
namespace CodexAIGC.MixedHodge.SmoothSingular
open ManifoldDifferentialForms
variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] [TopologicalSpace N] [ChartedSpace G N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F G)
  [IsManifold I ∞ M] [IsManifold J ∞ N] [I.Boundaryless] [J.Boundaryless]

lemma zeroIntegrationNativeCyclesMap_naturality
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    zeroIntegrationNativeCyclesMap J ≫ cyclesMap (smoothSingularCochainPullback I J f hf) 0 =
      cyclesMap (manifoldDeRhamPullback I J f hf) 0 ≫ zeroIntegrationNativeCyclesMap I := by
  apply (cancel_mono ((smoothSingularCochainComplex (M := M) I).iCycles 0)).mp
  calc
    (zeroIntegrationNativeCyclesMap J ≫ cyclesMap (smoothSingularCochainPullback I J f hf) 0) ≫
        (smoothSingularCochainComplex I).iCycles 0 =
        ((manifoldDeRhamComplex J).iCycles 0 ≫ zeroIntegrationCochain J) ≫
          (smoothSingularCochainPullback I J f hf).f 0 := by
      rw [Category.assoc,cyclesMap_i,←Category.assoc,zeroIntegrationNativeCyclesMap_inclusion]
    _ = (manifoldDeRhamComplex J).iCycles 0 ≫
        ((manifoldDeRhamPullback I J f hf).f 0 ≫ zeroIntegrationCochain I) := by
      rw [Category.assoc,zeroIntegrationCochain_naturality]
    _ = (cyclesMap (manifoldDeRhamPullback I J f hf) 0 ≫
        (manifoldDeRhamComplex I).iCycles 0) ≫ zeroIntegrationCochain I := by
      rw [cyclesMap_i,Category.assoc]
    _ = (cyclesMap (manifoldDeRhamPullback I J f hf) 0 ≫
        zeroIntegrationNativeCyclesMap I) ≫ (smoothSingularCochainComplex I).iCycles 0 := by
      simp only [Category.assoc,zeroIntegrationNativeCyclesMap_inclusion]

lemma zeroIntegrationHomologyMap_naturality
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    zeroIntegrationHomologyMap J ≫ homologyMap (smoothSingularCochainPullback I J f hf) 0 =
      homologyMap (manifoldDeRhamPullback I J f hf) 0 ≫ zeroIntegrationHomologyMap I := by
  apply (cancel_epi ((manifoldDeRhamComplex (M := N) J).homologyπ 0)).mp
  calc
    (manifoldDeRhamComplex J).homologyπ 0 ≫
        (zeroIntegrationHomologyMap J ≫ homologyMap (smoothSingularCochainPullback I J f hf) 0) =
        zeroIntegrationNativeCyclesMap J ≫
          ((smoothSingularCochainComplex J).homologyπ 0 ≫
            homologyMap (smoothSingularCochainPullback I J f hf) 0) := by
      rw [←Category.assoc,zeroIntegrationHomologyMap_projection,Category.assoc]
    _ = zeroIntegrationNativeCyclesMap J ≫
        (cyclesMap (smoothSingularCochainPullback I J f hf) 0 ≫
          (smoothSingularCochainComplex I).homologyπ 0) := by
      rw [homologyπ_naturality]
    _ = (cyclesMap (manifoldDeRhamPullback I J f hf) 0 ≫
        zeroIntegrationNativeCyclesMap I) ≫ (smoothSingularCochainComplex I).homologyπ 0 := by
      rw [←Category.assoc,zeroIntegrationNativeCyclesMap_naturality]
    _ = cyclesMap (manifoldDeRhamPullback I J f hf) 0 ≫
        ((manifoldDeRhamComplex I).homologyπ 0 ≫ zeroIntegrationHomologyMap I) := by
      rw [Category.assoc,←zeroIntegrationHomologyMap_projection]
    _ = (manifoldDeRhamComplex J).homologyπ 0 ≫
        (homologyMap (manifoldDeRhamPullback I J f hf) 0 ≫ zeroIntegrationHomologyMap I) := by
      simp only [homologyπ_naturality_assoc]

end CodexAIGC.MixedHodge.SmoothSingular
