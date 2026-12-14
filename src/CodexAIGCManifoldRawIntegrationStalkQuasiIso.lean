import CodexAIGCRealPresheafStalkExactness
import CodexAIGCSmoothSingularSheafAugmentation
import CodexAIGCManifoldIntegrationQuasiIsoNeighborhoodBasis

/-! Actual raw integration stalk quasi-isomorphism is derived from the
proved neighborhood basis of local integration quasi-isomorphisms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open scoped Manifold ContDiff
open CategoryTheory Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.SmoothSingular
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [IsManifold I ∞ M] [I.Boundaryless]

def rawIntegrationStalkMap (x : M) :=
  ((TopCat.Presheaf.stalkFunctor (ModuleCat ℝ) x).mapHomologicalComplex
    (.up ℕ)).map (integrationPresheafCochainMap (M := M) I)

omit [FiniteDimensional ℝ E] in
lemma integrationPresheafHomologyMap_app_isIso (U : Opens M)
    (hU : QuasiIso (integrationCochainMap (M := U) I)) (n : ℕ) :
    IsIso ((homologyMap (integrationPresheafCochainMap (M := M) I) n).app (op U)) := by
  let F := (evaluation (Opens M)ᵒᵖ (ModuleCat ℝ)).obj (op U)
  let C := manifoldFormPresheafComplex (M := M) I
  let D := smoothSingularPresheafComplex (M := M) I
  let f := integrationPresheafCochainMap (M := M) I
  letI : QuasiIso ((F.mapHomologicalComplex (.up ℕ)).map f) := hU
  have hcomp : IsIso ((mappedCohomologyIso F C n).hom ≫ F.map (homologyMap f n)) := by
    rw [← mappedCohomologyIso_naturality F f n]
    infer_instance
  exact (isIso_comp_left_iff (mappedCohomologyIso F C n).hom _).mp hcomp

instance rawIntegrationStalkMap_quasiIso (x : M) :
    QuasiIso (rawIntegrationStalkMap (M := M) I x) := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := TopCat.Presheaf.stalkFunctor (X := TopCat.of M) (ModuleCat ℝ) x
  let C := manifoldFormPresheafComplex (M := M) I
  let D := smoothSingularPresheafComplex (M := M) I
  let f := integrationPresheafCochainMap (M := M) I
  have hi : IsIso (F.map (homologyMap f n)) := by
    apply isIso_stalkMap_of_iso_subneighborhood
    intro V hxV
    obtain ⟨U,hxU,hUV,hQI⟩ := exists_manifoldIntegration_quasiIso_subneighborhood I x V hxV
    exact ⟨U,hxU,hUV,integrationPresheafHomologyMap_app_isIso I U hQI n⟩
  have hcomp : IsIso (homologyMap ((F.mapHomologicalComplex (.up ℕ)).map f) n ≫
      (mappedCohomologyIso F D n).hom) := by
    rw [mappedCohomologyIso_naturality F f n]
    infer_instance
  exact (isIso_comp_right_iff _ (mappedCohomologyIso F D n).hom).mp hcomp

end CodexAIGC.MixedHodge.SmoothSingular

