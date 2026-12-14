import CodexAIGCNativeGodementOpenSections

/-! The canonical variable-module Godement comparison is a genuine
isomorphism of real sheaves. Its coordinate formula agrees with the
canonical open-set product-of-stalks equivalences. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.NativeGodement
variable {M : Type} [TopologicalSpace M]

@[reassoc] lemma realGodementSectionProductIso_projection
    (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) (x : M) :
    (realGodementSectionProductIso A U).hom ≫
      ModuleCat.ofHom (LinearMap.proj x : (∀ y : M, realPointSection A U y) →ₗ[ℝ]
        realPointSection A U x) =
      ((projection ℝ (TopCat.of M) x).app A).hom.app (op U) := by
  simp only [realGodementSectionProductIso, Iso.trans_hom, Category.assoc,
    ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom]
  have hp := piComparison_comp_π (realOpenEvaluation U)
    (fun y => (pointFunctor ℝ (TopCat.of M) y).obj A) x
  calc
    _ = (realOpenEvaluation U).map (piObjIso (pointFunctor ℝ (TopCat.of M)) A).hom ≫
        (realOpenEvaluation U).map (Pi.π (fun y => (pointFunctor ℝ (TopCat.of M) y).obj A) x) :=
      congrArg (fun t => (realOpenEvaluation U).map
        (piObjIso (pointFunctor ℝ (TopCat.of M)) A).hom ≫ t) hp
    _ = (realOpenEvaluation U).map
        ((piObjIso (pointFunctor ℝ (TopCat.of M)) A).hom ≫ Pi.π _ x) :=
      ((realOpenEvaluation U).map_comp _ _).symm
    _ = _ := congrArg (realOpenEvaluation U).map
      (piObjIso_hom_comp_π (pointFunctor ℝ (TopCat.of M)) A x)

def realGodementOpenSectionEquiv (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    (((degreeZeroFunctor ℝ (TopCat.of M)).obj A).obj.obj (op U)) ≃ₗ[ℝ]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :=
  (realGodementSectionProductIso A U).toLinearEquiv.trans
    (realGodementActiveEquiv A U)

end CodexAIGC.MixedHodge.NativeGodement
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

lemma smoothModuleGodementIso_coordinate
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M)
    (s : ((smoothModuleRealForget (M := M) I).obj
      (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.obj (op U)) (x : U) :
    NativeGodement.realGodementOpenSectionEquiv
      ((smoothModuleRealForget (M := M) I).obj A) U
      ((smoothModuleRealGodementComparison I A).hom.app (op U) s) x =
        smoothGodementRealSectionEquiv I A U s x := by
  let C := (smoothModuleRealForget (M := M) I).obj A
  have hp := congrArg (fun f => f.hom.app (op U))
    (smoothModuleRealGodementComparison_projection I A (x : M))
  change (smoothModuleRealGodementComparison I A).hom.app (op U) ≫
    ((NativeGodement.projection ℝ (TopCat.of M) (x : M)).app C).hom.app (op U) =
      (smoothGodementPointMap I A (x : M)).hom.app (op U) at hp
  have hv := congrArg (fun f => f s) (smoothGodementPointMap_app I A U (x : M) x.property)
  change (NativeGodement.realPointSectionCast C U (x : M) x.property).hom
    ((NativeGodement.realGodementSectionProductIso C U).hom
      ((smoothModuleRealGodementComparison I A).hom.app (op U) s) (x : M)) = _
  have hprod := congrArg (fun f => f ((smoothModuleRealGodementComparison I A).hom.app (op U) s))
    (NativeGodement.realGodementSectionProductIso_projection C U (x : M))
  change (NativeGodement.realGodementSectionProductIso C U).hom
      ((smoothModuleRealGodementComparison I A).hom.app (op U) s) (x : M) =
    ((NativeGodement.projection ℝ (TopCat.of M) (x : M)).app C).hom.app (op U)
      ((smoothModuleRealGodementComparison I A).hom.app (op U) s) at hprod
  rw [hprod]
  have hc := congrArg (fun f => f s) hp
  change ((NativeGodement.projection ℝ (TopCat.of M) (x : M)).app C).hom.app (op U)
      ((smoothModuleRealGodementComparison I A).hom.app (op U) s) =
    (smoothGodementPointMap I A (x : M)).hom.app (op U) s at hc
  rw [hc]
  exact hv

instance smoothModuleRealGodementComparison_isIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    IsIso (smoothModuleRealGodementComparison I A) := by
  haveI : ∀ U : (Opens M)ᵒᵖ,
      IsIso ((smoothModuleRealGodementComparison I A).hom.app U) := by
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let e := NativeGodement.realGodementOpenSectionEquiv
      ((smoothModuleRealForget (M := M) I).obj A) (unop U)
    let d := smoothGodementRealSectionEquiv I A (unop U)
    have h (s) : e ((smoothModuleRealGodementComparison I A).hom.app U s) = d s := by
      funext x
      exact smoothModuleGodementIso_coordinate I A (unop U) s x
    constructor
    · intro s t hst
      apply d.injective
      rw [← h s, ← h t, hst]
    · intro y
      refine ⟨d.symm (e y),?_⟩
      apply e.injective
      rw [h, LinearEquiv.apply_symm_apply]
  haveI : IsIso (smoothModuleRealGodementComparison I A).hom :=
    NatIso.isIso_of_isIso_app _
  haveI : IsIso ((TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of M)).map
      (smoothModuleRealGodementComparison I A)) := ‹IsIso (smoothModuleRealGodementComparison I A).hom›
  exact isIso_of_reflects_iso (smoothModuleRealGodementComparison I A)
    (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of M))

def smoothModuleRealGodementIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :=
  asIso (smoothModuleRealGodementComparison I A)

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
