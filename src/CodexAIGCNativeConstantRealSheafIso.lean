import CodexAIGCNativeConstantRealPresheaf
import CodexAIGCRealModuleSheafification
import CodexAIGCLocalLocallyConstantSheafKernel

/-! Actual native constant-sheaf identification from proved local bijectivity,
using genuine sheafification and its native counit isomorphism. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
lemma nativeConstantRealToLocallyConstant_W :
    (Opens.grothendieckTopology E).W
      (nativeConstantRealToLocallyConstant (E := E)) :=
  (Opens.grothendieckTopology E).W_of_isLocallyBijective _

def nativeConstantRealSheafIso :
    (constantSheaf (Opens.grothendieckTopology E) (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ)) ≅ locallyConstantRealSheaf (E := E) := by
  letI : IsIso ((presheafToSheaf (Opens.grothendieckTopology E) (ModuleCat.{u} ℝ)).map
      (nativeConstantRealToLocallyConstant (E := E))) :=
    ((Opens.grothendieckTopology E).W_iff _).mp nativeConstantRealToLocallyConstant_W
  exact asIso ((presheafToSheaf (Opens.grothendieckTopology E) (ModuleCat.{u} ℝ)).map
      (nativeConstantRealToLocallyConstant (E := E))) ≪≫
    asIso ((sheafificationAdjunction (Opens.grothendieckTopology E)
      (ModuleCat.{u} ℝ)).counit.app (locallyConstantRealSheaf (E := E)))

def nativeConstantRealSheafInclusion :
    (constantSheaf (Opens.grothendieckTopology E) (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ)) ⟶ differentialFormSheaf (E := E) 0 :=
  (nativeConstantRealSheafIso (E := E)).hom ≫ locallyConstantSheafInclusion

lemma nativeConstantRealSheafInclusion_differential :
    nativeConstantRealSheafInclusion (E := E) ≫ formSheafDifferential (E := E) 0 = 0 := by
  simp only [nativeConstantRealSheafInclusion, Category.assoc,
    locallyConstantSheafInclusion_differential (E := E), CategoryTheory.Limits.comp_zero]

end CodexAIGC.MixedHodge.LocalDifferentialForms
