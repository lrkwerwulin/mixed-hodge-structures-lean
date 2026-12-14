import CodexAIGCSmoothModuleRealScalarForget
import CodexAIGCVariableModuleStalkAction
import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! Forgetting the real scalar structure commutes canonically with stalks.
The comparison is the actual filtered-colimit comparison, and its germ
square identifies the local smooth-function action on genuine real stalks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothModuleRealStalkAdditiveIso
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I)) (x : M) :
    (forget₂ (ModuleCat.{0} ℝ) AddCommGrpCat).obj
      (TopCat.Presheaf.stalk ((smoothModuleRealForget I).obj A).obj x) ≅
        TopCat.Presheaf.stalk A.val.presheaf x :=
  preservesColimitIso (forget₂ (ModuleCat.{0} ℝ) AddCommGrpCat)
    ((OpenNhds.inclusion (X := TopCat.of M) x).op ⋙
      ((smoothModuleRealForget I).obj A).obj)

omit [IsManifold I ∞ M] in
lemma smoothModuleRealStalkAdditiveIso_germ
    (A : SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I))
    (U : Opens M) (x : M) (hx : x ∈ U) :
    (forget₂ (ModuleCat.{0} ℝ) AddCommGrpCat).map
        (TopCat.Presheaf.germ ((smoothModuleRealForget I).obj A).obj U x hx) ≫
      (smoothModuleRealStalkAdditiveIso I A x).hom =
        TopCat.Presheaf.germ A.val.presheaf U x hx :=
  ι_preservesColimitIso_hom _ _
    (op (⟨U,hx⟩ : OpenNhds (X := TopCat.of M) x))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
