import CodexAIGCTensorGradedScalarTermNaturality
import CodexAIGCTensorWeightIndexedCanonical
import CodexAIGCCochainDirectSumScalar
import CodexAIGCCochainDirectSumIsomorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance sumScalarC_Q_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance sumScalarD_Q_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance sumScalarC_C_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance sumScalarD_C_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance sumScalarC_graded_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance sumScalarD_graded_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

def tensorGradedScalarSumIso (m : ℤ) :
    CochainDirectSum.scalarComplex
      (CochainDirectSum.complex (fun a : ℤ =>
        CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a)))) ≅
    CochainDirectSum.complex (fun a : ℤ =>
      CochainTensor.complex (C.toComplexBifiltered.weightGradedFiltered a).complex
        (D.toComplexBifiltered.weightGradedFiltered (m-a)).complex) :=
  CochainDirectSum.scalarComplexIso _ ≪≫
    CochainDirectSum.complexIso _ _ (fun a => (C.gradedPairScalarComplexIso D N M a (m-a)).symm)

def tensorGradedScalarComparisonIso (m : ℤ) :
    CochainDirectSum.scalarComplex
      (CochainDirectSum.complex (fun a : ℤ =>
        CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a)))) ≅
    ((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex :=
  C.tensorGradedScalarSumIso D N M m ≪≫
    C.toComplexBifiltered.toWeightedCochainComplex.tensorIndexedGradedComplexIso
      D.toComplexBifiltered.toWeightedCochainComplex N M m ≪≫
    (C.tensorRationalNativeWeightGradedIso D N M m).symm

def tensorGradedScalarCanonicalIso (m : ℤ) :
    CochainDirectSum.scalarComplex
      (CochainDirectSum.complex (fun a : ℤ =>
        CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a)))) ≅
    ((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex :=
  ((NativeScalarExtension.actualTensorFunctor (R:=ℚ) (S:=ℂ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).mapIso (C.toWeighted.tensorIndexedGradedComplexIso D.toWeighted N M m)

open scoped TensorProduct DirectSum in
theorem tensorGradedScalarSumIso_lof (m n a : ℤ)
    (z : ℂ) (v : (CochainTensor.complex (C.toWeighted.weightGraded a)
      (D.toWeighted.weightGraded (m-a))).X n) :
    ((C.tensorGradedScalarSumIso D N M m).hom.f n).hom
      (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℤ
        (fun a => (CochainTensor.complex (C.toWeighted.weightGraded a)
          (D.toWeighted.weightGraded (m-a))).X n) a v) =
    DirectSum.lof ℂ ℤ
      (fun a => (CochainTensor.complex (C.toComplexBifiltered.weightGradedFiltered a).complex
        (D.toComplexBifiltered.weightGradedFiltered (m-a)).complex).X n) a
      (((C.gradedPairScalarComplexIso D N M a (m-a)).inv.f n).hom (z ⊗ₜ[ℚ] v)) := by
  change DirectSum.lmap
    (fun a => ((C.gradedPairScalarComplexIso D N M a (m-a)).inv.f n).hom)
    (CochainDirectSum.scalarTermEquiv
      (fun a : ℤ => CochainTensor.complex (C.toWeighted.weightGraded a)
        (D.toWeighted.weightGraded (m-a))) n
      (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℤ
        (fun a => (CochainTensor.complex (C.toWeighted.weightGraded a)
          (D.toWeighted.weightGraded (m-a))).X n) a v)) = _
  rw [CochainDirectSum.scalarTermEquiv_tmul_lof]
  erw [DirectSum.lmap_lof]
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex