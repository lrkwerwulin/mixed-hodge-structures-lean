import CodexAIGCSmoothModuleRealGodementComparison

/-! Over an actual open set, the variable-module Godement sections are
canonically the product of native real stalks. The comparison uses the
canonical stalk colimit isomorphisms and is compatible with restriction
and the actual unit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothGodementRealSectionEquiv
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (U : Opens M) :
    (((smoothModuleRealForget (M := M) I).obj
      (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.obj (op U)) ≃ₗ[ℝ]
        (∀ x : U, ↑(TopCat.Presheaf.stalk ((smoothModuleRealForget (M := M) I).obj A).obj (x : M))) where
  toFun s x := (smoothModuleRealStalkIso I A (x : M)).inv (s x)
  invFun s x := (smoothModuleRealStalkIso I A (x : M)).hom (s x)
  left_inv s := by
    funext x
    change ((smoothModuleRealStalkIso I A (x : M)).inv ≫
      (smoothModuleRealStalkIso I A (x : M)).hom) (s x) = s x
    rw [Iso.inv_hom_id]
    rfl
  right_inv s := by
    funext x
    change ((smoothModuleRealStalkIso I A (x : M)).hom ≫
      (smoothModuleRealStalkIso I A (x : M)).inv) (s x) = s x
    rw [Iso.hom_inv_id]
    rfl
  map_add' s t := by funext x; exact map_add _ _ _
  map_smul' r s := by
    funext x
    change (smoothModuleRealStalkIso I A (x : M)).inv
      ((TopCat.Presheaf.germ (smoothFunctionRingSheaf (M := M) I).obj U (x : M) x.property)
        (smoothConstantScalarHom I U r) • s x) = _
    rw [← smoothStalkConstantScalarHom_germ I U (x : M) x.property r]
    exact map_smul _ r (s x)

omit [IsManifold I ∞ M] in
@[simp] lemma smoothGodementRealSectionEquiv_apply
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (U : Opens M)
    (s : ((smoothModuleRealForget (M := M) I).obj
      (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.obj (op U)) (x : U) :
    smoothGodementRealSectionEquiv I A U s x =
      (smoothModuleRealStalkIso I A (x : M)).inv (s x) := rfl

omit [IsManifold I ∞ M] in
lemma smoothGodementRealSectionEquiv_restriction
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    {U V : Opens M} (h : U ≤ V)
    (s : ((smoothModuleRealForget (M := M) I).obj
      (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.obj (op V)) (x : U) :
    smoothGodementRealSectionEquiv I A U
      (((smoothModuleRealForget (M := M) I).obj
        (variableGodementSheaf (smoothFunctionRingSheaf (M := M) I) A)).obj.map (homOfLE h).op s) x =
      smoothGodementRealSectionEquiv I A V s (Opens.inclusion h x) := rfl

omit [IsManifold I ∞ M] in
lemma smoothGodementRealSectionEquiv_unit
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (U : Opens M)
    (a : ((smoothModuleRealForget (M := M) I).obj A).obj.obj (op U)) (x : U) :
    smoothGodementRealSectionEquiv I A U
      (((smoothModuleRealForget (M := M) I).map
        (variableGodementSheafUnit (smoothFunctionRingSheaf (M := M) I) A)).hom.app (op U) a) x =
      TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj
        U (x : M) x.property a := by
  have h := congrArg (fun f => f a)
    (smoothModuleRealStalkIso_germ I A U (x : M) x.property)
  change (smoothModuleRealStalkIso I A (x : M)).hom
      (TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj
        U (x : M) x.property a) =
      (smoothModuleRealGerm I A U (x : M) x.property) a at h
  change (smoothModuleRealStalkIso I A (x : M)).inv
    ((smoothModuleRealGerm I A U (x : M) x.property) a) = _
  rw [← h]
  change ((smoothModuleRealStalkIso I A (x : M)).hom ≫
    (smoothModuleRealStalkIso I A (x : M)).inv)
      (TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj
        U (x : M) x.property a) = _
  rw [Iso.hom_inv_id]
  rfl

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


