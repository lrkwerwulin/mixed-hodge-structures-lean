import CodexAIGCTensorWeightTotalTerms
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open scoped TensorProduct DirectSum
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V]
 [AddCommGroup U] [Module K U]
theorem tensorWeightGradedEquiv_symm_pair (W : IncreasingFiltration K V)
    (Z : IncreasingFiltration K U) (m : ℤ) (i : TensorWeightIndex m)
    (t : W.Graded i.val.1 ⊗[K] Z.Graded i.val.2) :
    (tensorWeightGradedEquiv W Z m).symm
      (tensorPairGradedMap W Z i.val.1 i.val.2 m i.property t) =
      DirectSum.of (fun j : TensorWeightIndex m => W.Graded j.val.1 ⊗[K] Z.Graded j.val.2) i t := by
  rw [← tensorWeightGradedEquiv_of,LinearEquiv.symm_apply_apply]
end CodexAIGC.MixedHodge

universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K]
theorem coordinates_symm_lof (C D : CochainComplex (ModuleCat.{u} K) ℤ) (n : ℤ)
    (ij : DegreeIndex n) (t : C.X ij.val.1 ⊗[K] D.X ij.val.2) :
    (coordinates C D n).symm (DirectSum.lof K (DegreeIndex n)
      (fun ij => C.X ij.val.1 ⊗[K] D.X ij.val.2) ij t) =
      (ιTensorObj C D ij.val.1 ij.val.2 n ij.property).hom t := by
  apply (coordinates C D n).injective
  rw [LinearEquiv.apply_symm_apply,coordinates_inclusion]
end CodexAIGC.MixedHodge.CochainTensor
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
def tensorWeightGradedTotalOuter (n m : ℤ) :
    (⨁ ij : CochainTensor.DegreeIndex n,
      ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m) →ₗ[K]
    ⨁ ab : TensorWeightIndex m,
      (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n :=
  ((DirectSum.congrLinearEquiv (fun ij : CochainTensor.DegreeIndex n =>
      (tensorWeightGradedEquiv (C.weight ij.val.1) (D.weight ij.val.2) m).symm)).trans
      ((directSumSwap (K := K)
        (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
          (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)).trans
        (DirectSum.congrLinearEquiv (fun ab : TensorWeightIndex m =>
          (CochainTensor.coordinates (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) n).symm)))).toLinearMap

end CodexAIGC.MixedHodge.WeightedCochainComplex