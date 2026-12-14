import CodexAIGCBifilteredTensorGradedComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
theorem tensorWeightGradedEquiv_symm_hodge (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (m p : ℤ) :
    ((gradedHodge (W.tensorConvolution Z) (F.tensorConvolution G) m).step p).map
      (tensorWeightGradedEquiv W Z m).symm.toLinearMap =
    directSumSubspace (fun ab : TensorWeightIndex m =>
      ((gradedHodge W F ab.val.1).tensorConvolution (gradedHodge Z G ab.val.2)).step p) :=
  (Submodule.map_symm_eq_iff (tensorWeightGradedEquiv W Z m)).mpr
    (tensorWeightGradedEquiv_hodge W F Z G m p)
end CodexAIGC.MixedHodge
