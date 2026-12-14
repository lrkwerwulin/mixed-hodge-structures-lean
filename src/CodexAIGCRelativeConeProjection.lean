import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.RelativeConeProjection

variable {A : Type*} [Category A] [Preadditive A] [HasBinaryBiproducts A]
  {K L : CochainComplex A ℤ} (f : K ⟶ L)

def projection : (CochainComplex.mappingCone f)⟦(-1 : ℤ)⟧ ⟶ K :=
  -CochainComplex.HomComplex.Cocycle.homOf
    ((CochainComplex.mappingCone.fst f).leftShift (-1) 0 (by omega))

theorem projection_f (n : ℤ) : (projection f).f n =
    ((CochainComplex.mappingCone f).shiftFunctorObjXIso (-1) n (n-1) (by omega)).hom ≫
      HomologicalComplex.homotopyCofiber.fstX f (n-1) n (by change (n-1)+1=n; omega) := by
  simp only [projection, HomologicalComplex.neg_f_apply, CochainComplex.HomComplex.Cocycle.homOf_f]
  change -((((CochainComplex.mappingCone.fst f).1).leftShift
    (-1) 0 (by omega)).v n n (by omega)) = _
  rw [CochainComplex.HomComplex.Cochain.leftShift_v _ (-1) 0 (by omega) n n (by omega) (n-1) (by omega)]
  norm_num [CochainComplex.mappingCone.fst, CochainComplex.HomComplex.Cocycle.mk,
    CochainComplex.HomComplex.Cochain.mk_v]

end CodexAIGC.RelativeConeProjection
