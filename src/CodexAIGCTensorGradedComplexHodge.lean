import CodexAIGCTensorGradedHodgeIdentification
import CodexAIGCTensorWeightGradedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open scoped TensorProduct DirectSum
variable {K : Type} [Field K] (C D : BifilteredCochainComplex K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance complexGradedC_GE (a : ℤ) : (C.weightGradedFiltered a).complex.IsStrictlyGE N :=
  C.weightGradedFiltered_isStrictlyGE a N inferInstance
local instance complexGradedD_GE (b : ℤ) : (D.weightGradedFiltered b).complex.IsStrictlyGE M :=
  D.weightGradedFiltered_isStrictlyGE b M inferInstance

def tensorGradedSumHodgeStep (n m p : ℤ) : Submodule K
    ((C.toWeightedCochainComplex.tensorGradedSum D.toWeightedCochainComplex m).X n) :=
  directSumSubspace (fun ab : TensorWeightIndex m =>
    (((C.weightGradedFiltered ab.val.1).tensorFiltration
      (D.weightGradedFiltered ab.val.2) N M n).step p))

/-- The genuine weight-graded tensor cochain isomorphism preserves the full
induced Hodge filtration in both directions. -/
theorem tensorWeightGradedComplexIso_hom_hodge (n m p : ℤ) :
    (C.tensorGradedSumHodgeStep D N M n m p).map
      (((C.toWeightedCochainComplex.tensorWeightGradedComplexIso
        D.toWeightedCochainComplex N M m).hom.f n).hom) =
      (BifilteredWeightSplitting.gradedHodge ((C.tensor D N M).weight n)
        ((C.tensor D N M).filtration n) m).step p := by
  have h := C.tensorWeightGradedTotalTermEquiv_hodge D N M n m p
  simp only [tensorGradedTensorHodgeStep_eq C D N M] at h
  have hi := (Submodule.map_symm_eq_iff
    (C.toWeightedCochainComplex.tensorWeightGradedTotalTermEquiv
      D.toWeightedCochainComplex N M n m)).mpr h
  simpa only [tensorGradedSumHodgeStep,tensorGradedHodgeTransport,
    WeightedCochainComplex.tensorWeightGradedComplexIso] using! hi
end CodexAIGC.MixedHodge.BifilteredCochainComplex
