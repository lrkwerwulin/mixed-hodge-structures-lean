import CodexAIGCTensorWeightTotalClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)

def tensorOuterFirst (n m : ℤ) :
    (⨁ ij : CochainTensor.DegreeIndex n,
      ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m) →ₗ[K]
    ⨁ ij : CochainTensor.DegreeIndex n, ⨁ ab : TensorWeightIndex m,
      (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2 :=
  DirectSum.lmap (fun ij =>
    (tensorWeightGradedEquiv (C.weight ij.val.1) (D.weight ij.val.2) m).symm.toLinearMap)

def tensorOuterLast (n m : ℤ) :
    (⨁ ab : TensorWeightIndex m, ⨁ ij : CochainTensor.DegreeIndex n,
      (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) →ₗ[K]
    ⨁ ab : TensorWeightIndex m,
      (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n :=
  DirectSum.lmap (fun ab =>
    (CochainTensor.coordinates (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) n).symm.toLinearMap)

theorem tensorOuterLast_lof (n m : ℤ) (ab : TensorWeightIndex m) (ij : CochainTensor.DegreeIndex n)
    (t : (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) :
    C.tensorOuterLast D n m
      (DirectSum.lof K (TensorWeightIndex m) _ ab
        (DirectSum.lof K (CochainTensor.DegreeIndex n) _ ij t)) =
    DirectSum.lof K (TensorWeightIndex m)
      (fun ab => (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n) ab
      ((ιTensorObj (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)
        ij.val.1 ij.val.2 n ij.property).hom t) := by
  unfold tensorOuterLast
  rw [DirectSum.lmap_lof]
  congr 1
  change (CochainTensor.coordinates (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) n).symm
    (DirectSum.lof K (CochainTensor.DegreeIndex n)
      (fun ij => (C.weightGraded ab.val.1).X ij.val.1 ⊗[K] (D.weightGraded ab.val.2).X ij.val.2) ij t) = _
  exact CochainTensor.coordinates_symm_lof (C.weightGraded ab.val.1) (D.weightGraded ab.val.2) n ij t

variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
theorem tensorWeightGradedTotalOuter_eq (n m : ℤ) :
    C.tensorWeightGradedTotalOuter D n m =
      (C.tensorOuterLast D n m).comp
        ((directSumSwap (K := K)
          (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
            (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2)).toLinearMap.comp
            (C.tensorOuterFirst D n m)) := rfl
theorem tensorOuterFirst_lof_pair (n m : ℤ) (ij : CochainTensor.DegreeIndex n)
    (ab : TensorWeightIndex m)
    (t : (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) :
    C.tensorOuterFirst D n m
      (DirectSum.lof K (CochainTensor.DegreeIndex n) _ ij
        (tensorPairGradedMap (C.weight ij.val.1) (D.weight ij.val.2)
          ab.val.1 ab.val.2 m ab.property t)) =
    DirectSum.lof K (CochainTensor.DegreeIndex n) _ ij
      (DirectSum.lof K (TensorWeightIndex m) _ ab t) := by
  unfold tensorOuterFirst
  rw [DirectSum.lmap_lof]
  congr 1
  exact tensorWeightGradedEquiv_symm_pair (C.weight ij.val.1) (D.weight ij.val.2) m ab t

theorem tensorWeightGradedTotalOuter_lof_pair (n m : ℤ) (ij : CochainTensor.DegreeIndex n)
    (ab : TensorWeightIndex m)
    (t : (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) :
    C.tensorWeightGradedTotalOuter D n m
      (DirectSum.lof K (CochainTensor.DegreeIndex n) _ ij
        (tensorPairGradedMap (C.weight ij.val.1) (D.weight ij.val.2)
          ab.val.1 ab.val.2 m ab.property t)) =
    DirectSum.lof K (TensorWeightIndex m)
      (fun ab => (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n) ab
      ((ιTensorObj (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)
        ij.val.1 ij.val.2 n ij.property).hom t) := by
  rw [tensorWeightGradedTotalOuter_eq]
  simp only [LinearMap.comp_apply]
  rw [tensorOuterFirst_lof_pair]
  change C.tensorOuterLast D n m (directSumSwap (K := K)
    (V := fun ij : CochainTensor.DegreeIndex n => fun ab : TensorWeightIndex m =>
      (C.weight ij.val.1).Graded ab.val.1 ⊗[K] (D.weight ij.val.2).Graded ab.val.2) _) = _
  rw [directSumSwap_lof]
  exact C.tensorOuterLast_lof D n m ab ij t

theorem tensorWeightGradedTotalTermEquiv_apply (n m : ℤ)
    (x : ((C.tensor D N M).weightGraded m).X n) :
    C.tensorWeightGradedTotalTermEquiv D N M n m x =
      C.tensorWeightGradedTotalOuter D n m (C.tensorWeightGradedDegreeEquiv D N M n m x) := rfl
end CodexAIGC.MixedHodge.WeightedCochainComplex
