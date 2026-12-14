import CodexAIGCSmoothModuleRealStalkAction
import CodexAIGCVariableModuleGodementSheaf
import CodexAIGCNativeGodementFamilyDegreeZeroIso

/-! The canonical map from the actual variable-module Godement sheaf to
the native real Godement sheaf. Each factor is obtained from actual point
evaluation, the real stalk comparison, and the native stalk/skyscraper
adjunction. No arbitrary product or stalk equivalence is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothGodementPointEvaluation
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (x : M) (hx : x ∈ U) :
    (((smoothModuleRealForget (M := M) I).obj
      (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.obj (op U)) →ₗ[ℝ]
        variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x where
  toFun a := a ⟨x,hx⟩
  map_add' _ _ := rfl
  map_smul' r a := by
    change (TopCat.Presheaf.germ (smoothFunctionRingSheaf (M := M) I).obj U x hx)
        (smoothConstantScalarHom I U r) • a ⟨x,hx⟩ =
      smoothStalkConstantScalarHom I x r • a ⟨x,hx⟩
    rw [smoothStalkConstantScalarHom_germ I U x hx r]

def smoothGodementPointCocone
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    Cocone ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙
      ((smoothModuleRealForget (M := M) I).obj
        (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj) where
  pt := TopCat.Presheaf.stalk ((smoothModuleRealForget (M := M) I).obj A).obj x
  ι :=
    { app := fun U => ConcreteCategory.ofHom (C := ModuleCat.{0} ℝ)
        (smoothGodementPointEvaluation I A (unop U).1 x (unop U).2) ≫
          (smoothModuleRealStalkIso I A x).inv
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }

def smoothGodementPointMap
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    (smoothModuleRealForget (M := M) I).obj
        (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A) ⟶
      (NativeGodement.pointFunctor ℝ (TopCat.of M) x).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  (stalkSkyscraperSheafAdjunction (X := TopCat.of M) (C := ModuleCat.{0} ℝ) x).homEquiv _ _
    (colimit.desc _ (smoothGodementPointCocone I A x))

def smoothModuleRealGodementComparison
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).obj
        (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A) ⟶
      (NativeGodement.degreeZeroFunctor ℝ (TopCat.of M)).obj
        ((smoothModuleRealForget (M := M) I).obj A) :=
  Pi.lift (smoothGodementPointMap I A) ≫
    (piObjIso (NativeGodement.pointFunctor ℝ (TopCat.of M))
      ((smoothModuleRealForget (M := M) I).obj A)).inv

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothGodementPointMap_unit
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    (smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A) ≫
      smoothGodementPointMap I A x =
        (NativeGodement.pointUnit ℝ (TopCat.of M) x).app
          ((smoothModuleRealForget (M := M) I).obj A) := by
  let η := (smoothModuleRealForget (M := M) I).map
    (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)
  let L := TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of M) ⋙
    TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℝ) x
  have h : L.map η ≫ colimit.desc _ (smoothGodementPointCocone I A x) = 𝟙 _ := by
    apply colimit.hom_ext
    intro U
    change TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj
      (unop U).1 x (unop U).2 ≫ L.map η ≫
        colimit.desc _ (smoothGodementPointCocone I A x) = _
    dsimp only [L, Functor.comp_map]
    rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
    have hd : TopCat.Presheaf.germ
        ((smoothModuleRealForget (M := M) I).obj
          (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj
        (unop U).1 x (unop U).2 ≫
          colimit.desc _ (smoothGodementPointCocone I A x) =
        (smoothGodementPointCocone I A x).ι.app U := colimit.ι_desc _ _
    change η.hom.app (op (unop U).1) ≫
      (TopCat.Presheaf.germ
        ((smoothModuleRealForget (M := M) I).obj
          (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj
        (unop U).1 x (unop U).2 ≫
        colimit.desc _ (smoothGodementPointCocone I A x)) =
      TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj
        (unop U).1 x (unop U).2 ≫ 𝟙 _
    rw [hd]
    change ConcreteCategory.ofHom (C := ModuleCat.{0} ℝ)
      (smoothModuleRealGerm I A (unop U).1 x (unop U).2) ≫
        (smoothModuleRealStalkIso I A x).inv = _
    rw [← smoothModuleRealStalkIso_germ I A (unop U).1 x (unop U).2]
    simp
  change η ≫ _ = _
  rw [smoothGodementPointMap, ← Adjunction.homEquiv_naturality_left, h]
  exact (stalkSkyscraperSheafAdjunction (X := TopCat.of M)
    (C := ModuleCat.{0} ℝ) x).homEquiv_id ((smoothModuleRealForget (M := M) I).obj A)

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothModuleRealGodementComparison_projection
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    smoothModuleRealGodementComparison I A ≫
      (NativeGodement.projection ℝ (TopCat.of M) x).app
        ((smoothModuleRealForget (M := M) I).obj A) = smoothGodementPointMap I A x := by
  simp [smoothModuleRealGodementComparison, NativeGodement.projection]

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothModuleRealGodementComparison_unit
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) :
    (smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A) ≫
      smoothModuleRealGodementComparison I A =
        (NativeGodement.augmentation ℝ (TopCat.of M)).app
          ((smoothModuleRealForget (M := M) I).obj A) := by
  apply (cancel_mono (piObjIso (NativeGodement.pointFunctor ℝ (TopCat.of M))
    ((smoothModuleRealForget (M := M) I).obj A)).hom).mp
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc, piObjIso_hom_comp_π]
  change (smoothModuleRealForget (M := M) I).map
      (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A) ≫
    smoothModuleRealGodementComparison I A ≫
      (NativeGodement.projection ℝ (TopCat.of M) x).app
        ((smoothModuleRealForget (M := M) I).obj A) = _
  rw [smoothModuleRealGodementComparison_projection]
  exact (smoothGodementPointMap_unit I A x).trans
    (NativeGodement.augmentation_projection_app ℝ (TopCat.of M)
      ((smoothModuleRealForget (M := M) I).obj A) x).symm

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


