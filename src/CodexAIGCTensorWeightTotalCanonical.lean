import CodexAIGCTensorWeightOuterMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
theorem tensorWeightGradedTotalTermEquiv_inclusion_class
    (n m i j a b : ℤ) (hij : i+j=n) (hab : a+b=m)
    (x : (C.weight i).step a) (y : (D.weight j).step b) :
    C.tensorWeightGradedTotalTermEquiv D N M n m
      (C.gradedTensorInclusion D N M n i j a b m hij hab
        (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
          ((D.weight j).gradedDenominator b).mkQ y)) =
      DirectSum.lof K (TensorWeightIndex m)
        (fun ab => (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n)
        ⟨(a,b),hab⟩
        ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom
          (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
            ((D.weight j).gradedDenominator b).mkQ y)) := by
  classical
  let t := tensorStepInclusion (C.weight i) (D.weight j) a b m (by omega) (x ⊗ₜ[K] y)
  rw [tensorWeightGradedTotalTermEquiv_apply,gradedTensorInclusion_class]
  change C.tensorWeightGradedTotalOuter D n m
    (C.tensorWeightGradedDegreeEquiv D N M n m
      (gradedClass ((C.tensorWeight D N M n).step m) ((C.tensorWeight D N M n).step (m-1))
        ⟨(ιTensorObj C.complex D.complex i j n hij).hom t,
          C.tensorWeight_inclusion_preserves D N M n i j hij m ⟨t,t.property,rfl⟩⟩)) = _
  rw [tensorWeightGradedDegreeEquiv_class]
  change C.tensorWeightGradedTotalOuter D n m
    (DirectSum.lof K (CochainTensor.DegreeIndex n) _ ⟨(i,j),hij⟩
      (tensorPairGradedMap (C.weight i) (D.weight j) a b m hab
        (((C.weight i).gradedDenominator a).mkQ x ⊗ₜ[K]
          ((D.weight j).gradedDenominator b).mkQ y))) = _
  exact C.tensorWeightGradedTotalOuter_lof_pair D n m ⟨(i,j),hij⟩ ⟨(a,b),hab⟩ _
theorem tensorWeightGradedTotalTermEquiv_inclusion
    (n m i j a b : ℤ) (hij : i+j=n) (hab : a+b=m)
    (t : (C.weight i).Graded a ⊗[K] (D.weight j).Graded b) :
    C.tensorWeightGradedTotalTermEquiv D N M n m
      (C.gradedTensorInclusion D N M n i j a b m hij hab t) =
      DirectSum.lof K (TensorWeightIndex m)
        (fun ab => (CochainTensor.complex (C.weightGraded ab.val.1) (D.weightGraded ab.val.2)).X n)
        ⟨(a,b),hab⟩
        ((ιTensorObj (C.weightGraded a) (D.weightGraded b) i j n hij).hom t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    obtain ⟨x,rfl⟩ := ((C.weight i).gradedDenominator a).mkQ_surjective x
    obtain ⟨y,rfl⟩ := ((D.weight j).gradedDenominator b).mkQ_surjective y
    exact C.tensorWeightGradedTotalTermEquiv_inclusion_class D N M n m i j a b hij hab x y
  | add x y hx hy => simp only [map_add,hx,hy]
end CodexAIGC.MixedHodge.WeightedCochainComplex
