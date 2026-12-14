import CodexAIGCTensorHodgeCoordinates
import CodexAIGCTensorWeightDegreeGraded
import CodexAIGCBifilteredTensorGradedImages
import CodexAIGCDirectSumGradedFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open scoped TensorProduct DirectSum
open BifilteredWeightSplitting
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
def tensorDegreeHodge (n : ℤ) := (C.tensorFiltration D N M n).map
  (CochainTensor.coordinates C.complex D.complex n).toLinearMap
  (CochainTensor.coordinates C.complex D.complex n).surjective
theorem tensorDegreeHodge_step (n p : ℤ) : (C.tensorDegreeHodge D N M n).step p =
    directSumSubspace (fun ij : CochainTensor.DegreeIndex n =>
      ((C.filtration ij.val.1).tensorConvolution (D.filtration ij.val.2)).step p) :=
  C.tensorHodge_coordinates D N M n p
def tensorDegreeGradedTransport (n m : ℤ) :=
  (subspacePairCast _ _ _ _
    (C.toWeightedCochainComplex.tensorDegreeStep_comap D.toWeightedCochainComplex N M n m).symm
    (C.toWeightedCochainComplex.tensorDegreeStep_comap D.toWeightedCochainComplex N M n (m-1)).symm).trans
      (QuotientTransport.comapGradedEquiv
        (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n m)
        (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n (m-1))
        (CochainTensor.coordinates C.complex D.complex n))
theorem tensorDegreeGradedTransport_hodge (n m p : ℤ) :
    ((gradedHodge ((C.tensor D N M).weight n) ((C.tensor D N M).filtration n) m).step p).map
      (C.tensorDegreeGradedTransport D N M n m).toLinearMap =
    (QuotientTransport.subquotientFiltration
      (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n m)
      (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n (m-1))
      (C.tensorDegreeHodge D N M n)).step p := by
  have he : (C.tensorDegreeGradedTransport D N M n m).toLinearMap =
      (QuotientTransport.comapGradedEquiv
        (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n m)
        (C.toWeightedCochainComplex.tensorDegreeStep D.toWeightedCochainComplex n (m-1))
        (CochainTensor.coordinates C.complex D.complex n)).toLinearMap.comp
      (subspacePairCast _ _ _ _
        (C.toWeightedCochainComplex.tensorDegreeStep_comap D.toWeightedCochainComplex N M n m).symm
        (C.toWeightedCochainComplex.tensorDegreeStep_comap D.toWeightedCochainComplex N M n (m-1)).symm).toLinearMap := rfl
  change ((((C.tensorFiltration D N M n).step p).comap
    ((C.toWeightedCochainComplex.tensorWeight D.toWeightedCochainComplex N M n).step m).subtype).map
    (gradedClass ((C.toWeightedCochainComplex.tensorWeight D.toWeightedCochainComplex N M n).step m)
      ((C.toWeightedCochainComplex.tensorWeight D.toWeightedCochainComplex N M n).step (m-1)))).map
    (C.tensorDegreeGradedTransport D N M n m).toLinearMap = _
  rw [he,Submodule.map_comp,subspacePairCast_induced_image]
  have hf : (C.tensorFiltration D N M n).step p =
      ((C.tensorDegreeHodge D N M n).step p).comap
        (CochainTensor.coordinates C.complex D.complex n).toLinearMap :=
    (Submodule.comap_map_eq_of_injective
      (CochainTensor.coordinates C.complex D.complex n).injective _).symm
  change ((((C.tensorFiltration D N M n).step p).comap _).map _).map _ = _
  rw [hf]
  exact QuotientTransport.comapGradedEquiv_filtration _ _
    (CochainTensor.coordinates C.complex D.complex n) (C.tensorDegreeHodge D N M n) p
end CodexAIGC.MixedHodge.BifilteredCochainComplex
