import CodexAIGCTensorGradedComplexHodge
import CodexAIGCTensorWeightIndexedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory
open scoped DirectSum
variable {K : Type} [Field K] (C D : BifilteredCochainComplex K)
  (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance indexedHodgeC_GE (a : ℤ) : (C.weightGradedFiltered a).complex.IsStrictlyGE N := C.weightGradedFiltered_isStrictlyGE a N inferInstance
local instance indexedHodgeD_GE (b : ℤ) : (D.weightGradedFiltered b).complex.IsStrictlyGE M := D.weightGradedFiltered_isStrictlyGE b M inferInstance

theorem tensorIndexedGradedComplexIso_hodge (n m p : ℤ) :
    (directSumSubspace (fun a : ℤ =>
      (((C.weightGradedFiltered a).tensorFiltration
        (D.weightGradedFiltered (m-a)) N M n).step p))).map
      (((C.toWeightedCochainComplex.tensorIndexedGradedComplexIso
        D.toWeightedCochainComplex N M m).hom.f n).hom) =
      (((C.tensor D N M).weightGradedFiltered m).filtration n).step p := by
  let family := C.toWeightedCochainComplex.tensorGradedFamily D.toWeightedCochainComplex m
  let e := tensorWeightIndexEquiv m
  let E := CochainDirectSum.reindexTermEquiv family e n
  have hr := CochainDirectSum.reindexComplexIso_subspace family e n
    (fun ab : TensorWeightIndex m =>
      (((C.weightGradedFiltered ab.val.1).tensorFiltration
        (D.weightGradedFiltered ab.val.2) N M n).step p))
  have hi := (Submodule.map_symm_eq_iff E).mpr hr
  change (directSumSubspace (fun a : ℤ =>
    (((C.weightGradedFiltered a).tensorFiltration
      (D.weightGradedFiltered (m-a)) N M n).step p))).map
      ((((C.toWeightedCochainComplex.tensorWeightGradedComplexIso
        D.toWeightedCochainComplex N M m).hom.f n).hom).comp E.symm.toLinearMap) = _
  rw [Submodule.map_comp]
  have he : (directSumSubspace (fun a : ℤ =>
      (((C.weightGradedFiltered a).tensorFiltration
        (D.weightGradedFiltered (m-a)) N M n).step p))).map E.symm.toLinearMap =
      C.tensorGradedSumHodgeStep D N M n m p := by
    simpa only [e, family, tensorGradedSumHodgeStep] using! hi
  rw [he]
  simpa only [] using! C.tensorWeightGradedComplexIso_hom_hodge D N M n m p
end CodexAIGC.MixedHodge.BifilteredCochainComplex