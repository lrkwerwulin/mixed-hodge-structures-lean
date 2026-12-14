import CodexAIGCModuleSheafAdditiveColimits
import Mathlib.Algebra.Category.ModuleCat.Stalk

/-! The true additive stalk of a variable-ring module sheaf carries the
true ring-stalk action. Germ maps preserve this action semilinearly. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge
variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)
  (A : SheafOfModules.{0} R)

def variableModuleStalk (x : X) : ModuleCat ↑(TopCat.Presheaf.stalk R.obj x) :=
  ModuleCat.of _ ↑(TopCat.Presheaf.stalk A.val.presheaf x)

def variableModuleGerm (U : Opens X) (x : X) (hx : x ∈ U) :
    A.val.obj (op U) →ₛₗ[(TopCat.Presheaf.germ R.obj U x hx).hom]
      variableModuleStalk R A x where
  toFun := TopCat.Presheaf.germ A.val.presheaf U x hx
  map_add' := map_add _
  map_smul' r a := A.val.germ_ringCat_smul x U hx r a

@[simp] lemma variableModuleGerm_apply (U : Opens X) (x : X) (hx : x ∈ U)
    (a : A.val.obj (op U)) :
    variableModuleGerm R A U x hx a = TopCat.Presheaf.germ A.val.presheaf U x hx a := rfl

end CodexAIGC.MixedHodge
