import CodexAIGCWeightGradedScalarComplex
import CodexAIGCBifilteredTensorIsoFiltration
import CodexAIGCRationalTensorCohomologyScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance pairC_Q_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance pairD_Q_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance
local instance pairC_C_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance pairD_C_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance pairC_native_GE (a : ℤ) : (C.toComplexBifiltered.weightGradedFiltered a).complex.IsStrictlyGE N := C.toComplexBifiltered.weightGradedFiltered_isStrictlyGE a N inferInstance
local instance pairD_native_GE (a : ℤ) : (D.toComplexBifiltered.weightGradedFiltered a).complex.IsStrictlyGE M := D.toComplexBifiltered.weightGradedFiltered_isStrictlyGE a M inferInstance
local instance pairC_extend_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.toComplexBifiltered.complex.IsStrictlyGE N := (C.weightGradedHodgeFiltered a).toDoubleFiltered.complexified_boundedBelow N
local instance pairD_extend_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.toComplexBifiltered.complex.IsStrictlyGE M := (D.weightGradedHodgeFiltered a).toDoubleFiltered.complexified_boundedBelow M
/-- Native tensor of two actual complex weight-graded complexes compares to the actual complexification of their rational tensor. -/
def gradedPairScalarComplexIso (a b : ℤ) :
    CochainTensor.complex (C.toComplexBifiltered.weightGradedFiltered a).complex
      (D.toComplexBifiltered.weightGradedFiltered b).complex ≅
    (((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensor
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M).complexifiedComplex) :=
  CochainTensor.complexIso (C.weightGradedScalarComplexIso a) (D.weightGradedScalarComplexIso b) ≪≫
    ((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorNativeScalarIso
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M).symm

theorem gradedPairScalarComplexIso_hodge (a b n p : ℤ) :
    (((C.toComplexBifiltered.weightGradedFiltered a).tensorFiltration
      (D.toComplexBifiltered.weightGradedFiltered b) N M n).step p).map
        (((C.gradedPairScalarComplexIso D N M a b).hom.f n).hom) =
    ((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorHodge
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M n).step p := by
  change (_ : Submodule ℂ _).map
    ((((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorNativeScalarIso
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M).inv.f n).hom.comp
        ((CochainTensor.complexIso (C.weightGradedScalarComplexIso a)
          (D.weightGradedScalarComplexIso b)).hom.f n).hom) = _
  rw [Submodule.map_comp]
  have ht := BifilteredCochainComplex.tensorComplexIso_hodge
    (C := C.toComplexBifiltered.weightGradedFiltered a) (D := D.toComplexBifiltered.weightGradedFiltered b)
    (C' := (C.weightGradedHodgeFiltered a).toDoubleFiltered.toComplexBifiltered)
    (D' := (D.weightGradedHodgeFiltered b).toDoubleFiltered.toComplexBifiltered)
    (C.weightGradedScalarComplexIso a) (D.weightGradedScalarComplexIso b)
    (C.weightGradedScalarComplexIso_hom_hodge a) (D.weightGradedScalarComplexIso_hom_hodge b)
    N M N M n p
  rw [ht]
  exact BifilteredCochainComplex.component_inv_hodge
    ((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorNativeScalarIso
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M)
    ((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorNativeScalarIso_hodge
      (D.weightGradedHodgeFiltered b).toDoubleFiltered N M) n p
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex