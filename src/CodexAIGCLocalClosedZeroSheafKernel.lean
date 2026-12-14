import CodexAIGCLocalClosedZeroSheaf
import CodexAIGCLocalDeRhamSheafComplex
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! The actual native sheaf kernel of the degree-zero exterior differential,
with its universal property proved on genuine module-valued sections. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.LocalDifferentialForms
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def closedZeroSheafInclusion :
    closedZeroSheaf (E := E) ⟶ differentialFormSheaf (E := E) 0 :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom
        (LinearMap.ker (exteriorDerivativeOn U.unop.isOpen.uniqueDiffOn 0)).subtype
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        change formRestriction f.unop.le 0 a.val =
          (deRhamDegreePresheaf (E := E) 0).map f a.val
        exact (deRhamDegreePresheaf_map_apply 0 f.unop a.val).symm }

theorem closedZeroSheafInclusion_differential :
    closedZeroSheafInclusion (E := E) ≫ formSheafDifferential (E := E) 0 = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  change ModuleCat.ofHom
    (LinearMap.ker (exteriorDerivativeOn U.unop.isOpen.uniqueDiffOn 0)).subtype ≫
      (deRhamComplexOn U.unop.isOpen).d 0 1 = 0
  rw [deRhamComplexOn_d]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact a.property

def closedZeroSheafKernelLift
    {S : TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E)}
    (f : S ⟶ differentialFormSheaf (E := E) 0)
    (hf : f ≫ formSheafDifferential (E := E) 0 = 0) :
    S ⟶ closedZeroSheaf (E := E) :=
  ObjectProperty.homMk
    { app := fun U => ModuleCat.ofHom ((f.hom.app U).hom.codRestrict _ (by
        intro a
        have h := congrArg (fun g => g.hom.app U) hf
        have ha := congrArg (fun g => g a) h
        change ((f.hom.app U) ≫ (deRhamComplexOn U.unop.isOpen).d 0 1) a = 0 at ha
        rw [deRhamComplexOn_d] at ha
        exact ha))
      naturality := by
        intro U V g
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply Subtype.ext
        have h := congrArg (fun k => k a) (f.hom.naturality g)
        change (f.hom.app V) ((S.obj.map g) a) = formRestriction g.unop.le 0 ((f.hom.app U) a)
        change (f.hom.app V) ((S.obj.map g) a) =
          (deRhamDegreePresheaf (E := E) 0).map g ((f.hom.app U) a) at h
        exact h.trans (deRhamDegreePresheaf_map_apply 0 g.unop ((f.hom.app U) a)) }

theorem closedZeroSheafKernelLift_fac
    {S : TopCat.Sheaf (ModuleCat.{u} ℝ) (TopCat.of E)}
    (f : S ⟶ differentialFormSheaf (E := E) 0)
    (hf : f ≫ formSheafDifferential (E := E) 0 = 0) :
    closedZeroSheafKernelLift f hf ≫ closedZeroSheafInclusion = f := by
  apply CategoryTheory.Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  rfl

def closedZeroSheafKernelIsLimit :
    IsLimit (KernelFork.ofι (closedZeroSheafInclusion (E := E))
      closedZeroSheafInclusion_differential) :=
  KernelFork.IsLimit.ofι _ _
    (fun f hf => closedZeroSheafKernelLift f hf)
    closedZeroSheafKernelLift_fac (by
      intro S f hf m hm
      apply CategoryTheory.Sheaf.hom_ext
      apply NatTrans.ext
      funext U
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      have h := congrArg (fun g => g.hom.app U) hm
      exact congrArg (fun g => g a) h)

end CodexAIGC.MixedHodge.LocalDifferentialForms
