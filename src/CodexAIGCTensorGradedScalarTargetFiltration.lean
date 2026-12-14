import CodexAIGCTensorGradedScalarHodge
import CodexAIGCDirectSumScalarTargetCohomology
import CodexAIGCRawScalarCohomologyFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct DirectSum
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance targetScalarC_Q_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance targetScalarD_Q_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance targetScalarC_graded_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance targetScalarD_graded_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

def tensorGradedScalarTargetIso (m : ℤ) :
    CochainDirectSum.complex (fun a : ℤ => CochainDirectSum.scalarComplex
      (CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a)))) ≅
    ((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex :=
  CochainDirectSum.scalarSumTargetIso _ _
    (C.toWeighted.tensorIndexedGradedComplexIso D.toWeighted N M m)

def tensorGradedComplexSumHodgeStep (m n p : ℤ) : Submodule ℂ
    ((CochainDirectSum.complex (fun a : ℤ => CochainDirectSum.scalarComplex
      (CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))))).X n) :=
  directSumSubspace (fun a : ℤ =>
    (((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorHodge
      (D.weightGradedHodgeFiltered (m-a)).toDoubleFiltered N M n).step p))

theorem tensorGradedScalarTargetIso_hodge (m n p : ℤ) :
    (C.tensorGradedComplexSumHodgeStep D N M m n p).map
      (((C.tensorGradedScalarTargetIso D N M m).hom.f n).hom) =
      ((C.tensor D N M).gradedHodge m n).step p := by
  let Q := fun a : ℤ => CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))
  let S := fun a : ℤ => (((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorHodge
    (D.weightGradedHodgeFiltered (m-a)).toDoubleFiltered N M n).step p)
  let E := CochainDirectSum.scalarTermEquiv Q n
  have hf := CochainDirectSum.scalarTermEquiv_subspace Q n S
  have hi := (Submodule.map_symm_eq_iff E).mpr hf
  change (directSumSubspace S).map
    ((((C.tensorGradedScalarCanonicalIso D N M m).hom.f n).hom).comp E.symm.toLinearMap) = _
  rw [Submodule.map_comp]
  have he : (directSumSubspace S).map E.symm.toLinearMap =
      C.tensorGradedScalarSumHodgeStep D N M m n p := by
    simpa only [S, Q, tensorGradedScalarSumHodgeStep] using! hi
  rw [he]
  exact C.tensorGradedScalarCanonicalIso_hodge D N M m n p

def tensorGradedScalarTargetCohomologyEquiv (m n : ℤ) :
    ((CochainDirectSum.complex (fun a : ℤ => CochainDirectSum.scalarComplex
      (CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))))).homology n) ≃ₗ[ℂ]
      Carrier ((C.tensor D N M).weightGraded m |>.homology n) :=
  CochainDirectSum.scalarSumTargetCohomologyEquiv _ _
    (C.toWeighted.tensorIndexedGradedComplexIso D.toWeighted N M m) n

theorem tensorGradedScalarTargetCohomologyEquiv_hodge (m n p : ℤ) :
    (CochainCohomologySubspaces.inducedSubspace
      (CochainDirectSum.complex (fun a : ℤ => CochainDirectSum.scalarComplex
        (CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))))) n
      (C.tensorGradedComplexSumHodgeStep D N M m n p)).map
        (C.tensorGradedScalarTargetCohomologyEquiv D N M m n).toLinearMap =
      (((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered.cohomologyHodge n).step p := by
  let A := CochainDirectSum.complex (fun a : ℤ => CochainDirectSum.scalarComplex
    (CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))))
  let B := ((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered
  let e := C.tensorGradedScalarTargetIso D N M m
  change (CochainCohomologySubspaces.inducedSubspace A n
    (C.tensorGradedComplexSumHodgeStep D N M m n p)).map
    ((((CochainDirectSum.factorScalarCohomologyIso B.complex n).hom).hom).comp
      ((((homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) n).mapIso e).hom).hom)) = _
  rw [Submodule.map_comp]
  have hi := CochainCohomologySubspaces.iso_inducedSubspace_eq A B.complexifiedComplex e n
    (C.tensorGradedComplexSumHodgeStep D N M m n p) ((B.hodge n).step p)
    (C.tensorGradedScalarTargetIso_hodge D N M m n p)
  rw [hi]
  exact CochainDirectSum.factorScalarCohomologyIso_induced_hodge B n p
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex