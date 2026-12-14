import CodexAIGCLocalLocallyConstantNeighborhood
import CodexAIGCLocalClosedZeroPresheaf
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! Genuine section evaluation and constant-section maps to and from the
native locally constant stalk. Coefficients are universe-lifted reals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E]

def locallyConstantSectionEvaluation (U : Opens E) (x : E) (hx : x ∈ U) :
    LocallyConstant U ℝ →ₗ[ℝ] ULift.{u} ℝ where
  toFun f := ULift.up (f ⟨x, hx⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def locallyConstantCoefficientSection (U : Opens E) :
    ULift.{u} ℝ →ₗ[ℝ] LocallyConstant U ℝ where
  toFun c := LocallyConstant.const U c.down
  map_add' a b := by
    apply LocallyConstant.ext
    intro x
    rfl
  map_smul' r a := by
    apply LocallyConstant.ext
    intro x
    rfl

def locallyConstantEvaluationCocone (x : E) :
    Cocone ((OpenNhds.inclusion (X := TopCat.of E) x).op ⋙
      locallyConstantRealPresheaf (E := E)) where
  pt := ModuleCat.of ℝ (ULift.{u} ℝ)
  ι :=
    { app := fun U => ModuleCat.ofHom
        (locallyConstantSectionEvaluation U.unop.val x U.unop.property)
      naturality := by
        intro U V g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        rfl }

def locallyConstantStalkEvaluation (x : E) :
    (locallyConstantRealPresheaf (E := E)).stalk x ⟶ ModuleCat.of ℝ (ULift.{u} ℝ) :=
  colimit.desc _ (locallyConstantEvaluationCocone x)

theorem locallyConstantStalkEvaluation_germ (U : Opens E) (x : E) (hx : x ∈ U) :
    (locallyConstantRealPresheaf (E := E)).germ U x hx ≫ locallyConstantStalkEvaluation x =
      ModuleCat.ofHom (locallyConstantSectionEvaluation U x hx) := by
  exact colimit.ι_desc (locallyConstantEvaluationCocone x) (op ⟨U, hx⟩)

def locallyConstantConstantGerm (x : E) :
    ModuleCat.of ℝ (ULift.{u} ℝ) ⟶ (locallyConstantRealPresheaf (E := E)).stalk x :=
  ModuleCat.ofHom (locallyConstantCoefficientSection ⊤) ≫
    (locallyConstantRealPresheaf (E := E)).Γgerm x

end CodexAIGC.MixedHodge.LocalDifferentialForms
