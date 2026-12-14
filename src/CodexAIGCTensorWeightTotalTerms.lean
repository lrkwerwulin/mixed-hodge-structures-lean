import CodexAIGCTensorWeightDegreeClasses
import CodexAIGCDirectSumSwap
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

def tensorWeightGradedTotalTermEquiv (n m : ℤ) :
    ((C.tensor D N M).weightGraded m).X n ≃ₗ[K]
      ⨁ ab : TensorWeightIndex m,
        (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n :=
  (C.tensorWeightGradedDegreeEquiv D N M n m).trans
    ((DirectSum.congrLinearEquiv (fun ij : CochainTensor.DegreeIndex n =>
      (tensorWeightGradedEquiv (C.weight ij.val.1) (D.weight ij.val.2) m).symm)).trans
      ((directSumSwap (K := K)
        (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
          (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)).trans
        (DirectSum.congrLinearEquiv (fun ab : TensorWeightIndex m =>
          (CochainTensor.coordinates (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) n).symm))))
end CodexAIGC.MixedHodge.WeightedCochainComplex
