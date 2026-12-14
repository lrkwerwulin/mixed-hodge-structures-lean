import CodexAIGCTensorGradedPairScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance scalarClassC_Q_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance scalarClassD_Q_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

theorem gradedPairScalarComplexIso_class (n i j a b : ℤ) (hij : i+j=n)
    (z : ℂ) (x : (C.weight i).step a) (y : (D.weight j).step b) :
    ((C.gradedPairScalarComplexIso D N M a b).hom.f n).hom
      ((ιTensorObj (C.toComplexBifiltered.weightGradedFiltered a).complex
        (D.toComplexBifiltered.weightGradedFiltered b).complex i j n hij).hom
        (((C.toComplexBifiltered.weight i).gradedDenominator a).mkQ
          (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weight i).step a) (z ⊗ₜ[ℚ] x)) ⊗ₜ[ℂ]
         ((D.toComplexBifiltered.weight j).gradedDenominator b).mkQ
          (Submodule.toBaseChange.toLinearEquiv ℂ ((D.weight j).step b) (1 ⊗ₜ[ℚ] y)))) =
      z ⊗ₜ[ℚ] (ιTensorObj (C.weightGradedHodgeFiltered a).complex
        (D.weightGradedHodgeFiltered b).complex i j n hij).hom
        (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[ℚ]
         ((D.weight j).gradedDenominator b).mkQ y) := by
  let A := (C.weightGradedHodgeFiltered a).toDoubleFiltered
  let B := (D.weightGradedHodgeFiltered b).toDoubleFiltered
  change (A.tensorScalarCoordinates B n).symm
    (((CochainTensor.complexIso (C.weightGradedScalarComplexIso a)
      (D.weightGradedScalarComplexIso b)).hom.f n).hom _) = _
  rw [CochainTensor.complexIso_hom, CochainTensor.tensorHom_inclusion]
  change (A.tensorScalarCoordinates B n).symm
    ((ιTensorObj A.complexifiedComplex B.complexifiedComplex i j n hij).hom
      (ambientGradedComparison ((C.weight i).step a) ((C.weight i).step (a-1)) ((C.weight i).predecessor_le a)
        (gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ ((C.weight i).step a) (z ⊗ₜ[ℚ] x))) ⊗ₜ[ℂ]
       ambientGradedComparison ((D.weight j).step b) ((D.weight j).step (b-1)) ((D.weight j).predecessor_le b)
        (gradedClass _ _ (Submodule.toBaseChange.toLinearEquiv ℂ ((D.weight j).step b) (1 ⊗ₜ[ℚ] y))))) = _
  rw [ambientGradedComparison_tmul_class, ambientGradedComparison_tmul_class]
  apply (A.tensorScalarCoordinates B n).injective
  rw [LinearEquiv.apply_symm_apply]
  symm
  exact A.tensorScalarCoordinates_generator B n ⟨(i,j),hij⟩ z
    (((C.weight i).gradedDenominator a).mkQ x) (((D.weight j).gradedDenominator b).mkQ y)
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex