import CodexAIGCRationalTensorHodgeImages
import CodexAIGCRationalTensorCohomologyScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance tensorWeightScalarC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance tensorWeightScalarD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
/-- Actual complexification of the rational tensor weight equals the native complex tensor weight under the actual scalar chain isomorphism. -/
theorem tensorScalarCoordinates_weight (n m : ℤ) :
    (((C.tensor D N M).weight n).complexify.step m).map
      (C.tensorScalarCoordinates D n).toLinearMap =
    ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).weight n).step m := by
  let E := C.tensorScalarCoordinates D n
  change ((⨆ i : ℤ, (((C.weight i).tensorConvolution (D.weight (n-i))).step m).map
    (CochainTensor.inclusion C.complex D.complex n i).hom).baseChange ℂ).map E.toLinearMap = _
  rw [tensor_baseChange_iSup,Submodule.map_iSup]
  change (⨆ i : ℤ, _) = ⨆ i : ℤ,
    (((C.toComplexBifiltered.weight i).tensorConvolution
      (D.toComplexBifiltered.weight (n-i))).step m).map
        (CochainTensor.inclusion C.complexifiedComplex D.complexifiedComplex n i).hom
  congr 1
  funext i
  rw [baseChange_map]
  have hv : (((C.weight i).tensorConvolution (D.weight (n-i))).step m).baseChange ℂ =
      (((C.toComplexBifiltered.weight i).tensorConvolution
        (D.toComplexBifiltered.weight (n-i))).step m).map
          (tensorComplexificationEquiv (V := C.complex.X i) (U := D.complex.X (n-i))).symm.toLinearMap := by
    change (⨆ a : ℤ, tensorSubspace ((C.weight i).step a) ((D.weight (n-i)).step (m-a))).baseChange ℂ = _
    rw [tensor_baseChange_iSup]
    simp only [tensorSubspace_baseChange]
    rw [← Submodule.map_iSup]
    rfl
  rw [hv,← Submodule.map_comp,← Submodule.map_comp]
  have he : E.toLinearMap.comp
      (((CochainTensor.inclusion C.complex D.complex n i).hom.baseChange ℂ).comp
        (tensorComplexificationEquiv (V := C.complex.X i) (U := D.complex.X (n-i))).symm.toLinearMap) =
      (CochainTensor.inclusion C.complexifiedComplex D.complexifiedComplex n i).hom := by
    rw [← LinearMap.comp_assoc]
    have hi := C.tensorScalarCoordinates_inclusion D n
      (⟨(i,n-i),by omega⟩ : CochainTensor.DegreeIndex n)
    change E.toLinearMap.comp ((CochainTensor.inclusion C.complex D.complex n i).hom.baseChange ℂ) =
      (CochainTensor.inclusion C.complexifiedComplex D.complexifiedComplex n i).hom.comp
        (tensorComplexificationEquiv (V := C.complex.X i) (U := D.complex.X (n-i))).toLinearMap at hi
    rw [hi,LinearMap.comp_assoc,LinearEquiv.comp_symm,LinearMap.comp_id]
  simpa only [LinearMap.comp_assoc] using! congrArg
    (fun f => (((C.toComplexBifiltered.weight i).tensorConvolution (D.toComplexBifiltered.weight (n-i))).step m).map f) he
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex