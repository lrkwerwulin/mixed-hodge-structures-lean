import CodexAIGCSmoothModuleGodementIso
import CodexAIGCSmoothModuleGodementQuotient
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! The actual module Godement quotient has a canonical isomorphism to
the native real quotient. Both quotient projections commute with this
isomorphism, through the actual germ unit square and cokernel universal
properties. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.NativeGodement
variable {M : Type} [TopologicalSpace M]

def realAugmentationCokernelIso (C : SheafCategory ℝ (TopCat.of M)) :
    cokernel ((augmentation ℝ (TopCat.of M)).app C) ≅
      (quotientFunctor ℝ (TopCat.of M)).obj C :=
  (PreservesCokernel.iso
    ((evaluation (SheafCategory ℝ (TopCat.of M)) (SheafCategory ℝ (TopCat.of M))).obj C)
    (augmentation ℝ (TopCat.of M))).symm

@[reassoc] lemma realAugmentationCokernelIso_projection
    (C : SheafCategory ℝ (TopCat.of M)) :
    cokernel.π ((augmentation ℝ (TopCat.of M)).app C) ≫
      (realAugmentationCokernelIso C).hom =
        (quotientProjection ℝ (TopCat.of M)).app C := by
  let e := PreservesCokernel.iso
    ((evaluation (SheafCategory ℝ (TopCat.of M)) (SheafCategory ℝ (TopCat.of M))).obj C)
    (augmentation ℝ (TopCat.of M))
  apply (cancel_mono e.hom).mp
  change (cokernel.π ((augmentation ℝ (TopCat.of M)).app C) ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (PreservesCokernel.π_iso_hom
    ((evaluation (SheafCategory ℝ (TopCat.of M)) (SheafCategory ℝ (TopCat.of M))).obj C)
    (augmentation ℝ (TopCat.of M))).symm

end CodexAIGC.MixedHodge.NativeGodement
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

def smoothModuleGodementNativeQuotientIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).obj (smoothModuleGodementQuotient I A) ≅
      (NativeGodement.quotientFunctor ℝ (TopCat.of M)).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  smoothModuleGodementQuotientRealIso I A ≪≫
    cokernel.mapIso
      ((smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A))
      ((NativeGodement.augmentation ℝ (TopCat.of M)).app
        ((smoothModuleRealForget (M := M) I).obj A))
      (Iso.refl _) (smoothModuleRealGodementIso I A)
      (by simpa only [Iso.refl_hom, Category.id_comp,
        smoothModuleRealGodementIso, asIso_hom] using
        smoothModuleRealGodementComparison_unit I A) ≪≫
    NativeGodement.realAugmentationCokernelIso
      ((smoothModuleRealForget (M := M) I).obj A)

@[reassoc] lemma smoothModuleGodementNativeQuotientIso_projection
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).map (smoothModuleGodementQuotientProjection I A) ≫
      (smoothModuleGodementNativeQuotientIso I A).hom =
        smoothModuleRealGodementComparison I A ≫
          (NativeGodement.quotientProjection ℝ (TopCat.of M)).app
            ((smoothModuleRealForget (M := M) I).obj A) := by
  let F := smoothModuleRealForget (M := M) I
  let u := variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A
  let v := (NativeGodement.augmentation ℝ (TopCat.of M)).app (F.obj A)
  let g := smoothModuleRealGodementIso I A
  have w : F.map u ≫ g.hom = (Iso.refl (F.obj A)).hom ≫ v := by
    simpa only [g, smoothModuleRealGodementIso, asIso_hom, Iso.refl_hom,
      Category.id_comp] using smoothModuleRealGodementComparison_unit I A
  let c := cokernel.mapIso (F.map u) v (Iso.refl _) g w
  let t := NativeGodement.realAugmentationCokernelIso (F.obj A)
  change (F.map (cokernel.π u) ≫
      (smoothModuleRealForgetCokernelIso I u).hom) ≫ c.hom ≫ t.hom = _
  calc
    _ = cokernel.π (F.map u) ≫ c.hom ≫ t.hom :=
      congrArg (fun a => a ≫ c.hom ≫ t.hom)
        (smoothModuleRealForgetCokernelIso_projection I u)
    _ = (g.hom ≫ cokernel.π v) ≫ t.hom := by
      exact congrArg (fun a => a ≫ t.hom)
        (cokernel.π_desc (F.map u) (g.hom ≫ cokernel.π v) _)
    _ = g.hom ≫ (NativeGodement.quotientProjection ℝ (TopCat.of M)).app (F.obj A) := by
      exact (Category.assoc _ _ _).trans (congrArg (fun a => g.hom ≫ a)
        (NativeGodement.realAugmentationCokernelIso_projection (F.obj A)))
    _ = _ := rfl
instance smoothModuleGodementNativeQuotientMap_isIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    IsIso (smoothModuleGodementNativeQuotientMap I A) := by
  have h : smoothModuleGodementNativeQuotientMap I A =
      (smoothModuleGodementNativeQuotientIso I A).hom := by
    haveI : Epi ((smoothModuleRealForget (M := M) I).map
        (smoothModuleGodementQuotientProjection I A)) := by
      dsimp only [smoothModuleGodementQuotientProjection]
      let u := variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A
      haveI : Epi ((smoothModuleRealForget (M := M) I).map (cokernel.π u) ≫
          (smoothModuleRealForgetCokernelIso I u).hom) := by
        rw [smoothModuleRealForgetCokernelIso_projection]
        infer_instance
      exact (epi_comp_iff_of_isIso
        ((smoothModuleRealForget (M := M) I).map (cokernel.π u))
        (smoothModuleRealForgetCokernelIso I u).hom).mp inferInstance
    apply (cancel_epi ((smoothModuleRealForget (M := M) I).map
      (smoothModuleGodementQuotientProjection I A))).mp
    exact (smoothModuleGodementNativeQuotientMap_projection I A).trans
      (smoothModuleGodementNativeQuotientIso_projection I A).symm
  rw [h]
  infer_instance

end CodexAIGC.MixedHodge.ManifoldDifferentialForms

