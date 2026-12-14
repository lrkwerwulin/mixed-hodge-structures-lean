import CodexAIGCSmoothContinuousCochainNaturality
import CodexAIGCSmoothSingularIntegrationSheafification
import CodexAIGCContinuousCochainSheafAugmentation

/-! The smooth/continuous comparison on actual open-set presheaf complexes,
followed by genuine degreewise sheafification. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
open ContinuousSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [I.Boundaryless]

def smoothContinuousOpenComparison :
    continuousOpenCochainPresheaf ℝ M ⟶ smoothSingularOpenCochainPresheaf I where
  app U := smoothSingularCochainRestriction (M := (unop U : Opens M)) I
  naturality U V f := by
    exact smoothSingularCochainRestriction_naturality I I
      (Opens.inclusion (leOfHom f.unop)) (contMDiff_inclusion (leOfHom f.unop))

def smoothContinuousPresheafComparison :
    continuousCochainPresheafComplex ℝ M ⟶ smoothSingularPresheafComplex I :=
  openCochainMapOfNatTrans (smoothContinuousOpenComparison I)

def smoothContinuousSheafComparison :
    continuousCochainSheafComplex ℝ M ⟶ smoothSingularSheafComplex I :=
  ((presheafToSheaf (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat ℝ)).mapHomologicalComplex (.up ℕ)).map
      (smoothContinuousPresheafComparison I)
end CodexAIGC.MixedHodge.SmoothSingular
