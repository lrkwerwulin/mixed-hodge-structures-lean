import CodexAIGCTensorWeightDegreeHodge
import CodexAIGCTensorWeightOuterMaps
import CodexAIGCBifilteredTensorGradedInverse
import CodexAIGCBifilteredWeightGradedComplex
import CodexAIGCDirectSumSubspaceTransport
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u v w
namespace CodexAIGC.MixedHodge
open scoped DirectSum
private theorem sumTransportSubspace {K : Type u} {I : Type v} {J : Type w} [Field K]
    [DecidableEq I] [DecidableEq J] {V : I → Type u} {A : I → J → Type u} {B : J → Type u}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module K (A i j)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)]
    (T : ∀ i, Submodule K (V i)) (S : ∀ i j, Submodule K (A i j))
    (R : ∀ j, Submodule K (B j))
    (f : ∀ i, V i →ₗ[K] ⨁ j, A i j) (g : ∀ j, (⨁ i, A i j) →ₗ[K] B j)
    (hf : ∀ i, (T i).map (f i) = directSumSubspace (S i))
    (hg : ∀ j, (directSumSubspace (fun i => S i j)).map (g j) = R j) :
    (((directSumSubspace T).map (DirectSum.lmap f)).map
      (directSumSwap (K := K)).toLinearMap).map (DirectSum.lmap g) = directSumSubspace R := by
  rw [DirectSumGradedFiltration.subspace_map_lmap]
  simp only [hf]
  rw [DirectSumGradedFiltration.subspace_map_swap,DirectSumGradedFiltration.subspace_map_lmap]
  simp only [hg]
end CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open scoped TensorProduct DirectSum
open BifilteredWeightSplitting
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
def tensorGradedTensorHodgeStep (n m p : ℤ) (ab : TensorWeightIndex m) :
    Submodule K ((CochainTensor.complex (C.toWeightedCochainComplex.weightGraded ab.val.1)
      (D.toWeightedCochainComplex.weightGraded ab.val.2)).X n) :=
  (directSumSubspace (V := fun ij : CochainTensor.DegreeIndex n =>
    (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)
    (fun ij : CochainTensor.DegreeIndex n =>
    ((gradedHodge (C.weight ij.val.1) (C.filtration ij.val.1) ab.val.1).tensorConvolution
      (gradedHodge (D.weight ij.val.2) (D.filtration ij.val.2) ab.val.2)).step p)).map
    (CochainTensor.coordinates (C.toWeightedCochainComplex.weightGraded ab.val.1)
      (D.toWeightedCochainComplex.weightGraded ab.val.2) n).symm.toLinearMap
def tensorGradedHodgeTransport (n m : ℤ) :
    ((C.toWeightedCochainComplex.tensor D.toWeightedCochainComplex N M).weight n).Graded m →ₗ[K]
      ⨁ ab : TensorWeightIndex m,
        (CochainTensor.complex (C.toWeightedCochainComplex.weightGraded ab.val.1)
          (D.toWeightedCochainComplex.weightGraded ab.val.2)).X n :=
  (C.toWeightedCochainComplex.tensorWeightGradedTotalTermEquiv D.toWeightedCochainComplex N M n m).toLinearMap
theorem tensorWeightGradedTotalTermEquiv_hodge (n m p : ℤ) :
    ((gradedHodge ((C.tensor D N M).weight n) ((C.tensor D N M).filtration n) m).step p).map
      (C.tensorGradedHodgeTransport D N M n m) =
    directSumSubspace (fun ab : TensorWeightIndex m =>
      C.tensorGradedTensorHodgeStep D n m p ab) := by
  classical
  let T : ∀ ij : CochainTensor.DegreeIndex n, Submodule K
    (((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m) := fun ij =>
      (gradedHodge ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2))
        ((C.filtration ij.val.1).tensorConvolution (D.filtration ij.val.2)) m).step p
  let S : ∀ (ij : CochainTensor.DegreeIndex n) (ab : TensorWeightIndex m),
    Submodule K ((C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) :=
    fun ij ab =>
    ((gradedHodge (C.weight ij.val.1) (C.filtration ij.val.1) ab.val.1).tensorConvolution
      (gradedHodge (D.weight ij.val.2) (D.filtration ij.val.2) ab.val.2)).step p
  have hfirst : ∀ ij : CochainTensor.DegreeIndex n,
      (T ij).map
        (tensorWeightGradedEquiv (C.weight ij.val.1) (D.weight ij.val.2) m).symm.toLinearMap =
      directSumSubspace (K := K) (V := fun ab : TensorWeightIndex m =>
        (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) (S ij) := by
    intro ij
    simpa only [] using! tensorWeightGradedEquiv_symm_hodge (C.weight ij.val.1) (C.filtration ij.val.1)
      (D.weight ij.val.2) (D.filtration ij.val.2) m p
  have hlast : ∀ ab : TensorWeightIndex m,
      (directSumSubspace (V := fun ij : CochainTensor.DegreeIndex n =>
    (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)
    (fun ij : CochainTensor.DegreeIndex n => S ij ab)).map
        (CochainTensor.coordinates (C.toWeightedCochainComplex.weightGraded ab.val.1)
          (D.toWeightedCochainComplex.weightGraded ab.val.2) n).symm.toLinearMap =
      C.tensorGradedTensorHodgeStep D n m p ab := by
    intro ab
    rfl
  have he : C.tensorGradedHodgeTransport D N M n m =
      (C.toWeightedCochainComplex.tensorOuterLast D.toWeightedCochainComplex n m).comp
        ((directSumSwap (K := K)
          (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
            (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)).toLinearMap.comp
          ((C.toWeightedCochainComplex.tensorOuterFirst D.toWeightedCochainComplex n m).comp
            (C.toWeightedCochainComplex.tensorWeightGradedDegreeEquiv D.toWeightedCochainComplex N M n m).toLinearMap)) := rfl
  rw [he,Submodule.map_comp,Submodule.map_comp,Submodule.map_comp,tensorWeightGradedDegreeEquiv_hodge]
  change (((directSumSubspace (K := K) (V := fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m) T).map
    (C.toWeightedCochainComplex.tensorOuterFirst D.toWeightedCochainComplex n m)).map
    (directSumSwap (K := K) (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
      (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)).toLinearMap).map
    (C.toWeightedCochainComplex.tensorOuterLast D.toWeightedCochainComplex n m) = _
  have h := sumTransportSubspace (K := K)
    (I := CochainTensor.DegreeIndex n) (J := TensorWeightIndex m)
    (V := fun ij : CochainTensor.DegreeIndex n =>
      ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m)
    (A := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
      (C.toWeightedCochainComplex.weightGraded ab.val.1).X ij.val.1 ⊗[K]
        (D.toWeightedCochainComplex.weightGraded ab.val.2).X ij.val.2)
    (B := fun ab : TensorWeightIndex m =>
      (CochainTensor.complex (C.toWeightedCochainComplex.weightGraded ab.val.1)
        (D.toWeightedCochainComplex.weightGraded ab.val.2)).X n) T S
    (fun ab : TensorWeightIndex m => C.tensorGradedTensorHodgeStep D n m p ab)
    (fun ij : CochainTensor.DegreeIndex n => (tensorWeightGradedEquiv (C.weight ij.val.1) (D.weight ij.val.2) m).symm.toLinearMap)
    (fun ab : TensorWeightIndex m => (CochainTensor.coordinates (C.toWeightedCochainComplex.weightGraded ab.val.1)
      (D.toWeightedCochainComplex.weightGraded ab.val.2) n).symm.toLinearMap) hfirst hlast
  simpa only [WeightedCochainComplex.tensorOuterFirst,WeightedCochainComplex.tensorOuterLast] using! h
end CodexAIGC.MixedHodge.BifilteredCochainComplex