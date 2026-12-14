import CodexAIGCRationalTensorScalarWeight
import CodexAIGCBifilteredGradedIsomorphism
import CodexAIGCWeightGradedScalarComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance nativeGrC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance nativeGrD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M

def tensorNativeWeightGradedIso (m : ℤ) :
    ((C.tensor D N M).toComplexBifiltered.weightGradedFiltered m).complex ≅
    ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weightGradedFiltered m).complex :=
  BifilteredCochainComplex.weightGradedComplexIso _ _ (C.tensorNativeScalarIso D N M)
    (C.tensorScalarCoordinates_weight D N M) m
/-- The actual rational tensor weight graded complex after genuine complexification is isomorphic to the native complex tensor's weight graded complex. -/
def tensorRationalNativeWeightGradedIso (m : ℤ) :
    ((C.tensor D N M).weightGradedHodgeFiltered m).toDoubleFiltered.complexifiedComplex ≅
    ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weightGradedFiltered m).complex :=
  ((C.tensor D N M).weightGradedScalarComplexIso m).symm ≪≫ C.tensorNativeWeightGradedIso D N M m

theorem tensorNativeWeightGradedIso_hodge (m n p : ℤ) :
    ((((C.tensor D N M).toComplexBifiltered.weightGradedFiltered m).filtration n).step p).map
      (((C.tensorNativeWeightGradedIso D N M m).hom.f n).hom) =
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weightGradedFiltered m).filtration n).step p :=
  BifilteredCochainComplex.weightGradedComplexIso_hodge _ _ (C.tensorNativeScalarIso D N M)
    (C.tensorScalarCoordinates_weight D N M) (C.tensorNativeScalarIso_hodge D N M) m n p

theorem tensorRationalNativeWeightGradedIso_hodge (m n p : ℤ) :
    (((C.tensor D N M).gradedHodge m n).step p).map
      (((C.tensorRationalNativeWeightGradedIso D N M m).hom.f n).hom) =
    (((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weightGradedFiltered m).filtration n).step p := by
  change (((C.tensor D N M).gradedHodge m n).step p).map
    ((((C.tensorNativeWeightGradedIso D N M m).hom.f n).hom).comp
      (((C.tensor D N M).weightGradedScalarComplexIso m).inv.f n).hom) = _
  rw [Submodule.map_comp]
  rw [(C.tensor D N M).weightGradedScalarComplexIso_inv_hodge]
  exact C.tensorNativeWeightGradedIso_hodge D N M m n p
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex