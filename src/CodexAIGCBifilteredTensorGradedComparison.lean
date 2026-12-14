import CodexAIGCBifilteredTensorGradedImages
import CodexAIGCDirectSumSubspaces
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct DirectSum
namespace CodexAIGC.MixedHodge
open BifilteredWeightSplitting
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
theorem tensorWeightGradedEquiv_hodge (W : IncreasingFiltration K V) (F : DecreasingFiltration K V)
    (Z : IncreasingFiltration K U) (G : DecreasingFiltration K U) (m p : ℤ) :
    (directSumSubspace (fun i : TensorWeightIndex m =>
      ((gradedHodge W F i.val.1).tensorConvolution (gradedHodge Z G i.val.2)).step p)).map
      (tensorWeightGradedEquiv W Z m).toLinearMap =
    (gradedHodge (W.tensorConvolution Z) (F.tensorConvolution G) m).step p := by
  classical
  rw [directSumSubspace_eq_iSup,Submodule.map_iSup,tensorGraded_hodge_eq_iSup]
  apply iSup_congr
  intro i
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro t
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,DirectSum.lof_eq_of] using!
    tensorWeightGradedEquiv_of W Z m i t
end CodexAIGC.MixedHodge
