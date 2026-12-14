import CodexAIGCVariableModuleStalkAction
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.RingHom

/-! Godement sections over U are the actual product of stalks at points
of U. Local ring sections act through their genuine stalk germs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge
variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)
  (A : SheafOfModules.{0} R)

abbrev variableGodementSections (U : Opens X) :=
  ∀ x : U, variableModuleStalk R A (x : X)

instance variableGodementSections_module (U : Opens X) :
    Module (R.obj.obj (op U)) (variableGodementSections R A U) := by
  letI (x : U) : Module (R.obj.obj (op U)) (variableModuleStalk R A (x : X)) :=
    Module.compHom _ (TopCat.Presheaf.germ R.obj U (x : X) x.property).hom
  infer_instance

def variableGodementUnit (U : Opens X) :
    A.val.obj (op U) →ₗ[R.obj.obj (op U)] variableGodementSections R A U where
  toFun a x := TopCat.Presheaf.germ A.val.presheaf U (x : X) x.property a
  map_add' a b := by
    funext x
    exact map_add _ a b
  map_smul' r a := by
    funext x
    exact A.val.germ_ringCat_smul (x : X) U x.property r a

@[simp] lemma variableGodementUnit_apply (U : Opens X) (a : A.val.obj (op U)) (x : U) :
    variableGodementUnit R A U a x =
      TopCat.Presheaf.germ A.val.presheaf U (x : X) x.property a := rfl

def variableGodementRestriction {U V : Opens X} (h : U ≤ V) :
    variableGodementSections R A V →ₛₗ[(R.obj.map (homOfLE h).op).hom]
      variableGodementSections R A U where
  toFun s x := s (Opens.inclusion h x)
  map_add' a b := rfl
  map_smul' r s := by
    funext x
    change (TopCat.Presheaf.germ R.obj V (x : X) (h x.property)) r • s (Opens.inclusion h x) =
      (TopCat.Presheaf.germ R.obj U (x : X) x.property) (R.obj.map (homOfLE h).op r) •
        s (Opens.inclusion h x)
    rw [TopCat.Presheaf.germ_res_apply]

lemma variableGodementUnit_restriction {U V : Opens X} (h : U ≤ V)
    (a : A.val.obj (op V)) :
    variableGodementRestriction R A h (variableGodementUnit R A V a) =
      variableGodementUnit R A U (A.val.map (homOfLE h).op a) := by
  funext x
  exact (TopCat.Presheaf.germ_res_apply A.val.presheaf (homOfLE h)
    (x : X) x.property a).symm

end CodexAIGC.MixedHodge

