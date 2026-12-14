import CodexAIGCTensorWeightTotalHodge
import CodexAIGCTensorHodgeCoordinates
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

local instance gradedC_GE (a : ℤ) : (C.weightGradedFiltered a).complex.IsStrictlyGE N :=
  C.weightGradedFiltered_isStrictlyGE a N inferInstance
local instance gradedD_GE (b : ℤ) : (D.weightGradedFiltered b).complex.IsStrictlyGE M :=
  D.weightGradedFiltered_isStrictlyGE b M inferInstance

/-- The coordinate description used in the total graded comparison is the
actual tensor filtration of the two weight-graded filtered complexes. -/
theorem tensorGradedTensorHodgeStep_eq (n m p : ℤ) (ab : TensorWeightIndex m) :
    C.tensorGradedTensorHodgeStep D n m p ab =
      (((C.weightGradedFiltered ab.val.1).tensorFiltration
        (D.weightGradedFiltered ab.val.2) N M n).step p) := by
  letI := C.weightGradedFiltered_isStrictlyGE ab.val.1 N inferInstance
  letI := D.weightGradedFiltered_isStrictlyGE ab.val.2 M inferInstance
  have h := tensorHodge_coordinates (C.weightGradedFiltered ab.val.1)
    (D.weightGradedFiltered ab.val.2) N M n p
  apply (Submodule.map_symm_eq_iff
    (CochainTensor.coordinates
      (C.toWeightedCochainComplex.weightGraded ab.val.1)
      (D.toWeightedCochainComplex.weightGraded ab.val.2) n)).mpr
  simpa only [weightGradedFiltered] using! h
end CodexAIGC.MixedHodge.BifilteredCochainComplex
