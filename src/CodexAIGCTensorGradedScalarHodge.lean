import CodexAIGCTensorGradedScalarCanonical
import CodexAIGCIndexedTensorGradedHodge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped DirectSum TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance gradedFpC_Q_GE : C.toWeighted.complex.IsStrictlyGE N := inferInstanceAs (C.complex.IsStrictlyGE N)
local instance gradedFpD_Q_GE : D.toWeighted.complex.IsStrictlyGE M := inferInstanceAs (D.complex.IsStrictlyGE M)
local instance gradedFpC_C_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance gradedFpD_C_C_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance gradedFpC_graded_GE (a : ℤ) : (C.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE N := C.weightGraded_isStrictlyGE a N inferInstance
local instance gradedFpD_graded_GE (a : ℤ) : (D.weightGradedHodgeFiltered a).toDoubleFiltered.complex.IsStrictlyGE M := D.weightGraded_isStrictlyGE a M inferInstance

local instance gradedFpC_native_GE (a : ℤ) : (C.toComplexBifiltered.weightGradedFiltered a).complex.IsStrictlyGE N := C.toComplexBifiltered.weightGradedFiltered_isStrictlyGE a N inferInstance
local instance gradedFpD_native_GE (a : ℤ) : (D.toComplexBifiltered.weightGradedFiltered a).complex.IsStrictlyGE M := D.toComplexBifiltered.weightGradedFiltered_isStrictlyGE a M inferInstance

def tensorGradedScalarSumHodgeStep (m n p : ℤ) : Submodule ℂ
    ((CochainDirectSum.scalarComplex (CochainDirectSum.complex (fun a : ℤ =>
      CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))))).X n) :=
  ⨆ a : ℤ, (((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorHodge
      (D.weightGradedHodgeFiltered (m-a)).toDoubleFiltered N M n).step p).map
    ((DirectSum.lof ℚ ℤ
      (fun a => (CochainTensor.complex (C.toWeighted.weightGraded a)
        (D.toWeighted.weightGraded (m-a))).X n) a).baseChange ℂ)

theorem tensorGradedScalarSumIso_hodge (m n p : ℤ) :
    (C.tensorGradedScalarSumHodgeStep D N M m n p).map
      (((C.tensorGradedScalarSumIso D N M m).hom.f n).hom) =
    directSumSubspace (fun a : ℤ =>
      (((C.toComplexBifiltered.weightGradedFiltered a).tensorFiltration
        (D.toComplexBifiltered.weightGradedFiltered (m-a)) N M n).step p)) := by
  let Q := fun a : ℤ => CochainTensor.complex (C.toWeighted.weightGraded a) (D.toWeighted.weightGraded (m-a))
  let S := fun a : ℤ => (((C.weightGradedHodgeFiltered a).toDoubleFiltered.tensorHodge
    (D.weightGradedHodgeFiltered (m-a)).toDoubleFiltered N M n).step p)
  let A := fun a : ℤ => CochainDirectSum.scalarComplex (Q a)
  let B := fun a : ℤ => CochainTensor.complex (C.toComplexBifiltered.weightGradedFiltered a).complex
    (D.toComplexBifiltered.weightGradedFiltered (m-a)).complex
  let E := fun a : ℤ => (C.gradedPairScalarComplexIso D N M a (m-a)).symm
  change (⨆ a : ℤ, (S a).map ((DirectSum.lof ℚ ℤ (fun a => (Q a).X n) a).baseChange ℂ)).map
    ((((CochainDirectSum.complexIso A B E).hom.f n).hom).comp
      (CochainDirectSum.scalarTermEquiv Q n).toLinearMap) = _
  rw [Submodule.map_comp, CochainDirectSum.scalarTermEquiv_subspace]
  rw [CochainDirectSum.complexIso_subspace]
  apply congrArg directSumSubspace
  funext a
  have hi := (Submodule.map_symm_eq_iff
    (Hom.isoApp (C.gradedPairScalarComplexIso D N M a (m-a)) n).toLinearEquiv).mpr
      (C.gradedPairScalarComplexIso_hodge D N M a (m-a) n p)
  simpa only [S, E] using! hi

theorem tensorGradedScalarComparisonIso_hodge (m n p : ℤ) :
    (C.tensorGradedScalarSumHodgeStep D N M m n p).map
      (((C.tensorGradedScalarComparisonIso D N M m).hom.f n).hom) =
      ((C.tensor D N M).gradedHodge m n).step p := by
  change (C.tensorGradedScalarSumHodgeStep D N M m n p).map
    ((((C.tensorRationalNativeWeightGradedIso D N M m).inv.f n).hom).comp
      ((((C.toComplexBifiltered.toWeightedCochainComplex.tensorIndexedGradedComplexIso
        D.toComplexBifiltered.toWeightedCochainComplex N M m).hom.f n).hom).comp
        (((C.tensorGradedScalarSumIso D N M m).hom.f n).hom))) = _
  rw [Submodule.map_comp, Submodule.map_comp, C.tensorGradedScalarSumIso_hodge]
  rw [BifilteredCochainComplex.tensorIndexedGradedComplexIso_hodge]
  have hi := (Submodule.map_symm_eq_iff
    (Hom.isoApp (C.tensorRationalNativeWeightGradedIso D N M m) n).toLinearEquiv).mpr
      (C.tensorRationalNativeWeightGradedIso_hodge D N M m n p)
  simpa only [] using! hi

theorem tensorGradedScalarCanonicalIso_hodge (m n p : ℤ) :
    (C.tensorGradedScalarSumHodgeStep D N M m n p).map
      (((C.tensorGradedScalarCanonicalIso D N M m).hom.f n).hom) =
      ((C.tensor D N M).gradedHodge m n).step p := by
  rw [←C.tensorGradedScalarComparisonIso_eq D N M m]
  exact C.tensorGradedScalarComparisonIso_hodge D N M m n p
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex