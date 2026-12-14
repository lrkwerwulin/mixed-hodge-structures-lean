import CodexAIGCRationalFilteredTensor
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance hodgeImagesC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance hodgeImagesD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M

theorem tensorHodge_step_images (n p : ℤ) :
    (C.tensorHodge D N M n).step p =
      ⨆ i : ℤ, (((C.hodge i).tensorConvolution (D.hodge (n-i))).step p).map
        (((CochainTensor.inclusion C.complex D.complex n i).hom.baseChange ℂ).comp
          (tensorComplexificationEquiv (V := C.complex.X i) (U := D.complex.X (n-i))).symm.toLinearMap) := by
  let E := C.tensorScalarCoordinates D n
  apply (Submodule.orderIsoMapComap E).injective
  change ((C.tensorHodge D N M n).step p).map E.toLinearMap =
    (⨆ i : ℤ, (((C.hodge i).tensorConvolution (D.hodge (n-i))).step p).map
      (((CochainTensor.inclusion C.complex D.complex n i).hom.baseChange ℂ).comp
        (tensorComplexificationEquiv (V := C.complex.X i) (U := D.complex.X (n-i))).symm.toLinearMap)).map E.toLinearMap
  have hleft : ((C.tensorHodge D N M n).step p).map E.toLinearMap =
      ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).step p := by
    change ((((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).step p).comap
      E.toLinearMap).map E.toLinearMap = _
    exact Submodule.map_comap_eq_of_surjective E.surjective _
  rw [hleft,Submodule.map_iSup]
  have ht : ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).step p =
      ⨆ i : ℤ, (((C.hodge i).tensorConvolution (D.hodge (n-i))).step p).map
        (CochainTensor.inclusion C.complexifiedComplex D.complexifiedComplex n i).hom := by
    simpa only [] using! BifilteredCochainComplex.tensorFiltration_step
      C.toComplexBifiltered D.toComplexBifiltered N M n p
  apply ht.trans
  congr 1
  funext i
  rw [← Submodule.map_comp]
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
  rw [he]
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex