import CodexAIGCVariableModuleGodementSections

/-! The genuine product-stalk module presheaf has actual restriction maps.
The natural germ unit uses the proved local scalar action and restriction square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge
variable {X : TopCat.{0}} (R : TopCat.Sheaf RingCat.{0} X)
  (A : SheafOfModules.{0} R)

def variableGodementPresheaf : PresheafOfModules.{0} R.obj where
  obj U := by
    letI := variableGodementSections_module R A (unop U)
    exact ModuleCat.of _ (variableGodementSections R A (unop U))
  map {U V} f := by
    letI := variableGodementSections_module R A (unop U)
    letI := variableGodementSections_module R A (unop V)
    exact
    ModuleCat.semilinearMapAddEquiv (R.obj.map f).hom
      (ModuleCat.of _ (variableGodementSections R A (unop U)))
      (ModuleCat.of _ (variableGodementSections R A (unop V)))
      (variableGodementRestriction R A (leOfHom f.unop))
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    funext x
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    funext x
    rfl

def variableGodementPresheafUnit : A.val ⟶ variableGodementPresheaf R A where
  app U := by
    letI := variableGodementSections_module R A (unop U)
    exact ModuleCat.ofHom (variableGodementUnit R A (unop U))
  naturality {U V} f := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (variableGodementUnit_restriction R A (leOfHom f.unop) a).symm

end CodexAIGC.MixedHodge
