import CodexAIGCRelativeConeProjection
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex CochainComplex
namespace CodexAIGC.RelativeConeTriangle
variable {A : Type*} [Category A] [Abelian A]

theorem projection_eq {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    RelativeConeProjection.projection f = (mappingCone.triangle f).invRotate.mor₁ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [RelativeConeProjection.projection_f,Triangle.invRotate,Triangle.mk_mor₁,
    HomologicalComplex.neg_f_apply,HomologicalComplex.comp_f,neg_neg]
  simp only [CochainComplex.shiftFunctor_map_f',mappingCone.triangle,HomComplex.Cocycle.homOf_f,
    HomComplex.Cocycle.rightShift_coe,HomComplex.Cocycle.coe_neg,HomComplex.Cochain.rightShift_neg,
    HomComplex.Cochain.neg_v]
  dsimp only [shiftEquiv,shiftEquiv',shiftFunctorCompIsoId,Iso.symm_inv,NatTrans.comp_app,
    Iso.trans_hom]
  simp only [HomologicalComplex.comp_f,CochainComplex.shiftFunctorAdd'_hom_app_f',
    CochainComplex.shiftFunctorZero_hom_app_f]
  simp only [Triangle.mk_mor₃,Triangle.mk_obj₁,Iso.symm_hom,
    CochainComplex.shiftFunctorAdd'_inv_app_f',HomComplex.Cocycle.homOf_f,
    HomComplex.Cocycle.rightShift_coe,HomComplex.Cocycle.coe_neg,
    HomComplex.Cochain.rightShift_neg,HomComplex.Cochain.neg_v,
    Preadditive.neg_comp,Preadditive.comp_neg,neg_neg]
  rw [HomComplex.Cochain.rightShift_v _ 1 0 (zero_add 1) (n + -1) (n + -1) (by omega) n (by omega)]
  simp [mappingCone.fst,HomComplex.Cocycle.mk,CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq,Category.assoc]
  rfl

end CodexAIGC.RelativeConeTriangle
