import CodexAIGCManifoldSmoothFunctionFormSheaf
import CodexAIGCRealModuleSheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Sites.Whiskering

/-! Constant real scalars act through actual constant smooth functions.
The forgetful functor retains each native module section and restriction,
and changes only its scalar ring to the real numbers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.ManifoldDifferentialForms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

def smoothConstantScalarHom (U : Opens M) :
    ℝ →+* (smoothFunctionRingSheaf (M := M) I).obj.obj (op U) :=
  ContMDiffMap.C

omit [IsManifold I ∞ M] in
@[simp] lemma smoothConstantScalarHom_apply (U : Opens M) (r : ℝ) :
    smoothConstantScalarHom I U r =
      (ContMDiffMap.C r : SmoothFunction (M := U) I) := rfl

def constantRealRingPresheaf : (Opens M)ᵒᵖ ⥤ RingCat :=
  (Functor.const (Opens M)ᵒᵖ).obj (RingCat.of ℝ)

def constantRealRingToSmoothPresheaf :
    constantRealRingPresheaf (M := M) ⟶ (smoothFunctionRingSheaf I).obj where
  app U := RingCat.ofHom (smoothConstantScalarHom I (unop U))
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro r
    apply Subtype.ext
    funext x
    rfl

def smoothModuleRealForget :
    SheafOfModules.{0} (smoothFunctionRingSheaf (M := M) I) ⥤
      TopCat.Sheaf (ModuleCat.{0} ℝ) (TopCat.of M) :=
  SheafOfModules.forgetToSheafModuleCat (smoothFunctionRingSheaf I) (op ⊤)
    (initialOpOfTerminal isTerminalTop) ⋙
  sheafCompose (Opens.grothendieckTopology (TopCat.of M))
    (ModuleCat.restrictScalars (smoothConstantScalarHom I ⊤))

end CodexAIGC.MixedHodge.ManifoldDifferentialForms
