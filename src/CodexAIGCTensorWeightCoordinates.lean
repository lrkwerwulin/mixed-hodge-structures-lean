import CodexAIGCGradedTensorComplexMap
import CodexAIGCDirectSumSubspaces
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.WeightedCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct DirectSum
variable {K : Type u} [Field K] (C D : WeightedCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

theorem tensorWeight_coordinates (n m : ℤ) :
    ((C.tensorWeight D N M n).step m).map
      (CochainTensor.coordinates C.complex D.complex n).toLinearMap =
    directSumSubspace (fun ij : CochainTensor.DegreeIndex n =>
      ((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m) := by
  classical
  change (⨆ i : ℤ, (((C.weight i).tensorConvolution (D.weight (n-i))).step m).map
    (CochainTensor.inclusion C.complex D.complex n i).hom).map _ = _
  rw [Submodule.map_iSup,directSumSubspace_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun i => ?_
    rintro x ⟨v,⟨t,ht,rfl⟩,rfl⟩
    have he := CochainTensor.coordinates_inclusion C.complex D.complex n
      (⟨(i,n-i),by omega⟩ : CochainTensor.DegreeIndex n) t
    apply (le_iSup (fun ij : CochainTensor.DegreeIndex n =>
      (((C.weight ij.val.1).tensorConvolution (D.weight ij.val.2)).step m).map
        (DirectSum.lof K (CochainTensor.DegreeIndex n) _ ij)) ⟨(i,n-i),by omega⟩)
    exact ⟨t,ht,he.symm⟩
  · refine iSup_le fun ij => ?_
    rcases ij with ⟨⟨i,j⟩,hij⟩
    have hj : j=n-i := by omega
    subst j
    rintro x ⟨t,ht,rfl⟩
    apply (le_iSup (fun i : ℤ =>
      ((((C.weight i).tensorConvolution (D.weight (n-i))).step m).map
        (CochainTensor.inclusion C.complex D.complex n i).hom).map
          (CochainTensor.coordinates C.complex D.complex n).toLinearMap) i)
    refine ⟨(CochainTensor.inclusion C.complex D.complex n i).hom t,⟨t,ht,rfl⟩,?_⟩
    exact CochainTensor.coordinates_inclusion C.complex D.complex n ⟨(i,n-i),hij⟩ t
end CodexAIGC.MixedHodge.WeightedCochainComplex
