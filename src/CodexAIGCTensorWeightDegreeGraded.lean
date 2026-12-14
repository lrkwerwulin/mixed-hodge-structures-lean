import CodexAIGCTensorWeightCoordinates
import CodexAIGCFilteredQuotientTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

def tensorDegreeStep (n m : ℤ) := directSumSubspace
  (fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m)

theorem tensorDegreeStep_comap (n m : ℤ) :
    (C.tensorDegreeStep D n m).comap
      (CochainTensor.coordinates C.complex D.complex n).toLinearMap =
      (C.tensorWeight D N M n).step m := by
  unfold tensorDegreeStep
  rw [← C.tensorWeight_coordinates D N M n m]
  exact Submodule.comap_map_eq_of_injective (CochainTensor.coordinates C.complex D.complex n).injective _

def tensorWeightGradedDegreeEquiv (n m : ℤ) :
    ((C.tensor D N M).weight n).Graded m ≃ₗ[K]
      ⨁ ij : CochainTensor.DegreeIndex n,
        ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m :=
  ((subspacePairCast _ _ _ _ (C.tensorDegreeStep_comap D N M n m).symm
    (C.tensorDegreeStep_comap D N M n (m-1)).symm).trans
      (QuotientTransport.comapGradedEquiv (C.tensorDegreeStep D n m)
        (C.tensorDegreeStep D n (m-1)) (CochainTensor.coordinates C.complex D.complex n))).trans
    (directSumGradedEquiv
      (fun ij : CochainTensor.DegreeIndex n =>
        ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m)
      (fun ij : CochainTensor.DegreeIndex n =>
        ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step (m-1))).symm
end CodexAIGC.MixedHodge.WeightedCochainComplex
