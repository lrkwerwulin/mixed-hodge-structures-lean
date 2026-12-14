import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SingleDegreeShiftIso

def iso {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (A : C) (q : ℤ) :
    (HomologicalComplex.single C (.up ℤ) q).obj A ≅
      (CochainComplex.shiftFunctor C (-q)).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj A) :=
  (((CochainComplex.singleFunctors C).shiftIso (-q) q 0 (by omega)).app A).symm

theorem normalized {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    (A : C) (q : ℤ) :
    (iso A q).hom.f q ≫
      (CochainComplex.shiftFunctorObjXIso
        ((HomologicalComplex.single C (.up ℤ) 0).obj A) (-q) q 0 (by omega)).hom ≫
      (singleObjXSelf (.up ℤ) 0 A).hom = (singleObjXSelf (.up ℤ) q A).hom := by
  simp [iso, CochainComplex.singleFunctors, HomologicalComplex.single,
    singleObjXSelf, singleObjXIsoOfEq, CochainComplex.shiftFunctorObjXIso, XIsoOfEq]

end CodexAIGC.SingleDegreeShiftIso
