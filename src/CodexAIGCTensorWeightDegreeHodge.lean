import CodexAIGCTensorDegreeGradedHodge
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open scoped TensorProduct DirectSum
open BifilteredWeightSplitting
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
theorem tensorWeightGradedDegreeEquiv_hodge (n m p : ℤ) :
    ((gradedHodge ((C.tensor D N M).weight n) ((C.tensor D N M).filtration n) m).step p).map
      (C.toWeightedCochainComplex.tensorWeightGradedDegreeEquiv D.toWeightedCochainComplex N M n m).toLinearMap =
    directSumSubspace (fun ij : CochainTensor.DegreeIndex n =>
      (gradedHodge ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2))
        ((C.filtration ij.val.1).tensorConvolution (D.filtration ij.val.2)) m).step p) := by
  let P := fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m
  let Q := fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step (m-1)
  let S := fun ij : CochainTensor.DegreeIndex n =>
    ((C.filtration ij.val.1).tensorConvolution (D.filtration ij.val.2)).step p
  have hq : (directSumSubspace (fun ij => ((S ij).comap (P ij).subtype).map (gradedClass (P ij) (Q ij)))).map
      (directSumGradedEquiv P Q).toLinearMap =
    (QuotientTransport.subquotientFiltration (directSumSubspace P) (directSumSubspace Q)
      (C.tensorDegreeHodge D N M n)).step p := by
    change _ = (((C.tensorDegreeHodge D N M n).step p).comap (directSumSubspace P).subtype).map _
    rw [tensorDegreeHodge_step]
    exact DirectSumGradedFiltration.graded_subspace_map P Q S
  have hi := (Submodule.map_symm_eq_iff (directSumGradedEquiv P Q)).mpr hq
  have he : (C.toWeightedCochainComplex.tensorWeightGradedDegreeEquiv D.toWeightedCochainComplex N M n m).toLinearMap =
      (directSumGradedEquiv P Q).symm.toLinearMap.comp
        (C.tensorDegreeGradedTransport D N M n m).toLinearMap := rfl
  rw [he,Submodule.map_comp,tensorDegreeGradedTransport_hodge]
  exact hi
end CodexAIGC.MixedHodge.BifilteredCochainComplex
