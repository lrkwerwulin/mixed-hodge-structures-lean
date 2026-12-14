import CodexAIGCCochainDirectSumReindex
import CodexAIGCTensorWeightGradedComplex
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory

def tensorWeightIndexEquiv (m : ℤ) : TensorWeightIndex m ≃ ℤ where
  toFun ab := ab.val.1
  invFun a := ⟨(a,m-a),by change a+(m-a)=m; omega⟩
  left_inv ab := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have h := ab.property; change ab.val.1+ab.val.2=m at h; dsimp; omega
  right_inv _ := rfl
namespace WeightedCochainComplex
variable {K : Type} [Field K] (C D : WeightedCochainComplex.{0} K)
  (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
def tensorIndexedGradedComplexIso (m : ℤ) :
    CochainDirectSum.complex (fun a : ℤ => CochainTensor.complex (C.weightGraded a) (D.weightGraded (m-a))) ≅
    (C.tensor D N M).weightGraded m :=
  (CochainDirectSum.reindexComplexIso (C.tensorGradedFamily D m) (tensorWeightIndexEquiv m)).symm ≪≫
    C.tensorWeightGradedComplexIso D N M m
end WeightedCochainComplex
end CodexAIGC.MixedHodge