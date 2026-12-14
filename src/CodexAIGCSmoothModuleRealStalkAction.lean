import CodexAIGCSmoothModuleRealStalkComparison
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! Constant smooth functions give the genuine real action on a variable
module stalk. The local germ maps are real linear, and form the actual
neighborhood cocone used to compare the native real stalk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothStalkConstantScalarHom (x : M) :
    ℝ →+* ↑(TopCat.Presheaf.stalk (smoothFunctionRingSheaf (M := M) I).obj x) :=
  (TopCat.Presheaf.germ (smoothFunctionRingSheaf (M := M) I).obj ⊤ x (by simp)).hom.comp
    (smoothConstantScalarHom I ⊤)

omit [IsManifold I ∞ M] in
lemma smoothStalkConstantScalarHom_germ (U : Opens M) (x : M)
    (hx : x ∈ U) (r : ℝ) :
    smoothStalkConstantScalarHom I x r =
      TopCat.Presheaf.germ (smoothFunctionRingSheaf (M := M) I).obj U x hx (smoothConstantScalarHom I U r) := by
  have h := TopCat.Presheaf.germ_res_apply (smoothFunctionRingSheaf (M := M) I).obj
    (homOfLE (show U ≤ ⊤ from le_top)) x hx (smoothConstantScalarHom I ⊤ r)
  exact h.symm

instance variableModuleStalk_realModule
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    Module ℝ (variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x) :=
  Module.compHom _ (smoothStalkConstantScalarHom I x)

def smoothModuleRealGerm
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (x : M) (hx : x ∈ U) :
    (((smoothModuleRealForget (M := M) I).obj A).obj.obj (op U)) →ₗ[ℝ]
      variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x where
  toFun a := TopCat.Presheaf.germ A.val.presheaf U x hx a
  map_add' a b := map_add _ a b
  map_smul' r a := by
    letI : Module ((smoothFunctionRingSheaf (M := M) I).obj.obj (op U))
        (((smoothModuleRealForget (M := M) I).obj A).obj.obj (op U)) :=
      (A.val.obj (op U)).isModule
    letI : Module
        ↑(TopCat.Presheaf.stalk (smoothFunctionRingSheaf (M := M) I).obj x)
        ↑(TopCat.Presheaf.stalk A.val.presheaf x) :=
      inferInstanceAs (Module _
        (variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x))
    change TopCat.Presheaf.germ A.val.presheaf U x hx
        (smoothConstantScalarHom I U r • (a : A.val.obj (op U))) =
      smoothStalkConstantScalarHom I x r •
        (TopCat.Presheaf.germ A.val.presheaf U x hx a :
          variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x)
    rw [A.val.germ_ringCat_smul,
      smoothStalkConstantScalarHom_germ I U x hx r]

def smoothModuleRealStalkCocone
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    Cocone ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙ ((smoothModuleRealForget (M := M) I).obj A).obj) where
  pt := ModuleCat.of ℝ (variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x)
  ι :=
    { app := fun U => ConcreteCategory.ofHom (C := ModuleCat.{0} ℝ)
        (smoothModuleRealGerm I A (unop U).1 x (unop U).2)
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        exact TopCat.Presheaf.germ_res_apply A.val.presheaf
          ((OpenNhds.inclusion (X := TopCat.of M) x).map f.unop)
          x (unop V).2 a }

def smoothModuleRealStalkCoconeIsColimit
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    IsColimit (smoothModuleRealStalkCocone I A x) := by
  apply isColimitOfReflects (forget₂ (ModuleCat.{0} ℝ) AddCommGrpCat.{0})
  change IsColimit
    (colimit.cocone ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙ A.val.presheaf))
  exact colimit.isColimit _

def smoothModuleRealStalkIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    TopCat.Presheaf.stalk ((smoothModuleRealForget (M := M) I).obj A).obj x ≅
      ModuleCat.of ℝ (variableModuleStalk (smoothFunctionRingSheaf (M := M) I) A x) :=
  (colimit.isColimit _).coconePointUniqueUpToIso
    (smoothModuleRealStalkCoconeIsColimit I A x)

omit [IsManifold I ∞ M] in
@[reassoc] lemma smoothModuleRealStalkIso_germ
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (x : M) (hx : x ∈ U) :
    TopCat.Presheaf.germ ((smoothModuleRealForget (M := M) I).obj A).obj U x hx ≫
      (smoothModuleRealStalkIso I A x).hom =
        ConcreteCategory.ofHom (C := ModuleCat.{0} ℝ)
          (smoothModuleRealGerm I A U x hx) := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙
      ((smoothModuleRealForget (M := M) I).obj A).obj))
    (smoothModuleRealStalkCoconeIsColimit I A x)
    (op (⟨U,hx⟩ : OpenNhds (X := TopCat.of M) x))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms


