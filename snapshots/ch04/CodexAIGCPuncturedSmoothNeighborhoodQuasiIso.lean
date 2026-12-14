import CodexAIGCChartSectionDeRhamComparison
import CodexAIGCPuncturedSmoothSectionComparison
import CodexAIGCSheafQuasiIsoNeighborhoodBasis
import CodexAIGCExtendMapQuasiIsoEvaluation
import CodexAIGCPuncturedResolutionByOpenModel
import CodexAIGCComplexSmoothRestrictedAcyclicity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open scoped Manifold ContDiff

namespace CodexAIGC.PuncturedSmoothNeighborhoodQuasiIso

open MixedHodge.PetersSteenbrink.Ch04 MixedHodge.NativeModuleSheaves MixedHodge
open AnalyticRealAtlas PuncturedHolomorphicSmoothForms PuncturedSmoothDirectImageSections
open PuncturedSmoothDirectImageComplex

variable {X : AnalyticManifold} (D : SimpleNormalCrossingDivisor X)
local instance : ChartedSpace (Coordinates X) X.space := AnalyticRealAtlas.atlasChartedSpace X
local instance : IsManifold (𝓘(ℝ,Coordinates X)) ∞ X.space := AnalyticRealAtlas.atlasRealManifold X

/-- The original punctured complex and the direct image of the smooth
complex have isomorphic cohomology sheaves under their natural map. -/
theorem map_quasiIso : QuasiIso (PuncturedSmoothDirectImageComplex.map D) := by
  haveI : QuasiIso (extendMap (naturalMap D) ComplexShape.embeddingUpNat) := by
    apply SheafQuasiIsoNeighborhoodBasis.quasiIso
    intro x V hx
    let c := Classical.choice (D.adapted x)
    obtain ⟨W,r,hWV,hxW,hr,hChart,g,hg⟩ := SNCPuncturedChartNeighborhood.neighborhoods D V hx c
    refine ⟨W,hxW,hWV,?_⟩
    apply ExtendMapQuasiIsoEvaluation.quasiIso (OpenSectionsComparison.eval ℂ W) ComplexShape.embeddingUpNat
    exact PuncturedSmoothSectionComparison.quasiIso D W (ChartSectionDeRhamComparison.quasiIso c
      (fun _ h => hChart h.1) hr g hg)
  unfold PuncturedSmoothDirectImageComplex.map ExtendToFunctorMap.map
  infer_instance

/-- Proposition 4.3 for the canonical map from the ordinary direct image
of the original holomorphic complex to its derived direct image. -/
theorem original_quasiIso :
    QuasiIso (directImageToDerived ℂ D.inclusion (openHolomorphicDeRhamPlus D)) := by
  letI := map_quasiIso D
  exact PuncturedResolutionByOpenModel.quasiIso D (PuncturedSmoothDirectImageComplex.map D)
    (ComplexSmoothRestrictedAcyclicity.directImage (𝓘(ℝ,Coordinates X)) D.inclusion)

#print axioms map_quasiIso
#print axioms original_quasiIso

end CodexAIGC.PuncturedSmoothNeighborhoodQuasiIso
