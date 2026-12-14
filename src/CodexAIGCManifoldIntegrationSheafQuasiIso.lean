import CodexAIGCManifoldRawIntegrationStalkQuasiIso
import CodexAIGCRealSheafificationStalkComplexIso

/-! Actual sheafified integration and constant augmentation are
quasi-isomorphisms, derived from genuine neighborhood comparisons and
all-stalk reflection. No raw global-section comparison is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace
namespace CodexAIGC.MixedHodge.SmoothSingular
open NativeGodement ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

instance sheafifiedIntegrationStalk_quasiIso (x : M) :
    QuasiIso (((godementStalkFunctor ℝ (TopCat.of M) x).mapHomologicalComplex
      (.up ℕ)).map (sheafifiedIntegrationCochainMap (M := M) I)) := by
  let C := manifoldFormPresheafComplex (M := M) I
  let D := smoothSingularPresheafComplex (M := M) I
  let f := integrationPresheafCochainMap (M := M) I
  let F := godementStalkFunctor ℝ (TopCat.of M) x
  let g := (F.mapHomologicalComplex (.up ℕ)).map (sheafifiedIntegrationCochainMap I)
  have hcomp : QuasiIso (realSheafificationStalkUnitMap x C ≫ g) := by
    letI : QuasiIso
      (((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapHomologicalComplex
        (.up ℕ)).map f) := rawIntegrationStalkMap_quasiIso I x
    have hraw : QuasiIso
        (((TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x).mapHomologicalComplex
          (.up ℕ)).map f ≫ realSheafificationStalkUnitMap x D) := inferInstance
    have hs := realSheafificationStalkUnitMap_naturality x f
    exact hs ▸ hraw
  letI := hcomp
  exact quasiIso_of_comp_left (realSheafificationStalkUnitMap x C) g

instance sheafifiedIntegrationCochainMap_quasiIso :
    QuasiIso (sheafifiedIntegrationCochainMap (M := M) I) := by
  constructor
  intro n
  rw [quasiIsoAt_iff]
  apply stalks_reflect_shortComplex_quasiIso ℝ (TopCat.of M)
  intro x
  have h : QuasiIsoAt
      (((godementStalkFunctor ℝ (TopCat.of M) x).mapHomologicalComplex
        (.up ℕ)).map (sheafifiedIntegrationCochainMap I)) n := inferInstance
  exact (quasiIsoAt_iff _ n).mp h

instance nativeManifoldIntegrationSheafMap_quasiIso :
    QuasiIso (nativeManifoldIntegrationSheafMap (M := M) I) := by
  unfold nativeManifoldIntegrationSheafMap
  infer_instance

instance manifoldConstantSmoothSingularAugmentation_quasiIso :
    QuasiIso (manifoldConstantSmoothSingularAugmentation (M := M) I) := by
  unfold manifoldConstantSmoothSingularAugmentation
  infer_instance

end CodexAIGC.MixedHodge.SmoothSingular
