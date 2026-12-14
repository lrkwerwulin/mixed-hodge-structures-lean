import CodexAIGCVariableModuleGodementPresheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The product-stalk presheaf satisfies genuine sheaf gluing: a section
is a point-indexed family, and compatible local families glue pointwise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge
variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)
  (A : SheafOfModules.{0} R)

theorem variableGodementPresheaf_isSheaf :
    Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (variableGodementPresheaf R A).presheaf := by
  classical
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U s hs
  choose idx hidx using fun x : (iSup U : Opens X) => Opens.mem_iSup.mp x.property
  let a : variableGodementSections R A (iSup U) :=
    fun x => s (idx x) ⟨(x : X),hidx x⟩
  refine ⟨a,?_,?_⟩
  · intro i
    funext x
    let y : (iSup U : Opens X) := ⟨(x : X), Opens.mem_iSup.mpr ⟨i,x.property⟩⟩
    have h := congrFun (hs (idx y) i) ⟨(x : X),hidx y,x.property⟩
    exact h
  · intro b hb
    funext x
    have h := congrFun (hb (idx x)) ⟨(x : X),hidx x⟩
    exact h

def variableGodementSheaf : SheafOfModules.{0} R :=
  ⟨variableGodementPresheaf R A,variableGodementPresheaf_isSheaf R A⟩

def variableGodementSheafUnit : A ⟶ variableGodementSheaf R A :=
  ⟨variableGodementPresheafUnit R A⟩

end CodexAIGC.MixedHodge
