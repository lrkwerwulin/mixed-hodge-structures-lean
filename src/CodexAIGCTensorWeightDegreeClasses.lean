import CodexAIGCTensorWeightDegreeGraded
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

theorem tensorWeightGradedDegreeEquiv_class (n m i j : ℤ) (hij : i+j=n)
    (t : ((C.weight i).tensorConvolution (D.weight j)).step m) :
    C.tensorWeightGradedDegreeEquiv D N M n m
      (gradedClass ((C.tensorWeight D N M n).step m) ((C.tensorWeight D N M n).step (m-1))
        ⟨(ιTensorObj C.complex D.complex i j n hij).hom t,
          C.tensorWeight_inclusion_preserves D N M n i j hij m ⟨t,t.property,rfl⟩⟩) =
      DirectSum.lof K (CochainTensor.DegreeIndex n)
        (fun ij => ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).Graded m)
        ⟨(i,j),hij⟩ (gradedClass _ _ t) := by
  classical
  let P := fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m
  let Q := fun ij : CochainTensor.DegreeIndex n =>
    ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step (m-1)
  let e := CochainTensor.coordinates C.complex D.complex n
  let x : (C.tensorWeight D N M n).step m :=
    ⟨(ιTensorObj C.complex D.complex i j n hij).hom t,
      C.tensorWeight_inclusion_preserves D N M n i j hij m ⟨t,t.property,rfl⟩⟩
  have hP : (directSumSubspace P).comap e.toLinearMap = (C.tensorWeight D N M n).step m :=
    C.tensorDegreeStep_comap D N M n m
  have hQ : (directSumSubspace Q).comap e.toLinearMap = (C.tensorWeight D N M n).step (m-1) :=
    C.tensorDegreeStep_comap D N M n (m-1)
  change (directSumGradedEquiv P Q).symm
    (QuotientTransport.comapGradedEquiv (directSumSubspace P) (directSumSubspace Q) e
      (subspacePairCast _ _ _ _ hP.symm
        hQ.symm (gradedClass _ _ x))) = _
  rw [subspacePairCast_class]
  dsimp only [tensorDegreeStep]
  rw [QuotientTransport.comapGradedEquiv_class]
  have he : e.ofSubmodule' (directSumSubspace P)
      (LinearEquiv.cast (R := K) (M := fun S : Submodule K _ => S)
        hP.symm x) =
      directSumNumeratorEquiv P (DirectSum.lof K (CochainTensor.DegreeIndex n) (fun ij => P ij) ⟨(i,j),hij⟩ t) := by
    apply Subtype.ext
    change e ((LinearEquiv.cast (R := K) (M := fun S : Submodule K _ => S)
      hP.symm x).val) = _
    rw [subspaceCast_val]
    change e ((ιTensorObj C.complex D.complex i j n hij).hom t) =
      DirectSum.lmap (fun ij => (P ij).subtype)
        (DirectSum.lof K (CochainTensor.DegreeIndex n) (fun ij => P ij) ⟨(i,j),hij⟩ t)
    rw [DirectSum.lmap_lof]
    exact CochainTensor.coordinates_inclusion C.complex D.complex n ⟨(i,j),hij⟩ t
  rw [he,← directSumGradedEquiv_lof_class,LinearEquiv.symm_apply_apply]
  rfl
end CodexAIGC.MixedHodge.WeightedCochainComplex
