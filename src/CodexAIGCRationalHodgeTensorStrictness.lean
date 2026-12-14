import CodexAIGCRationalFilteredTensor
import CodexAIGCBifilteredTensorStrictness
import CodexAIGCSpectralStrictTransport
import CodexAIGCRationalHodgeComplex
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge
open CategoryTheory Complexification
namespace FilteredRationalCochainComplex
variable (C D : FilteredRationalCochainComplex.{0})
theorem tensorHodge_differentialStrict (N M : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hC : C.toComplexBifiltered.DifferentialStrict)
    (hD : D.toComplexBifiltered.DifferentialStrict) (n p : ℤ) :
    CodexAIGC.FilteredLinearMap.Strict
      (((C.tensor D N M).complex.d n (n+1)).hom.baseChange ℂ)
      (((C.tensor D N M).hodge n).step p) (((C.tensor D N M).hodge (n+1)).step p) := by
  letI : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
  letI : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
  apply strict_transport (C.tensorScalarCoordinates D n) (C.tensorScalarCoordinates D (n+1))
    _ ((CochainTensor.complex C.complexifiedComplex D.complexifiedComplex).d n (n+1)).hom
  · apply LinearMap.ext
    intro x
    exact (congrArg (fun f => f.hom x) ((C.tensorScalarComplexIso D).hom.comm n (n+1))).symm
  · exact Submodule.map_comap_eq_of_surjective (C.tensorScalarCoordinates D n).surjective _
  · exact Submodule.map_comap_eq_of_surjective (C.tensorScalarCoordinates D (n+1)).surjective _
  · exact C.toComplexBifiltered.tensor_differentialStrict D.toComplexBifiltered hC hD N M n p
end FilteredRationalCochainComplex
namespace HodgeFilteredRationalCochainComplex
variable (C D : HodgeFilteredRationalCochainComplex.{0})
def tensor (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    HodgeFilteredRationalCochainComplex.{0} := by
  letI : C.toDoubleFiltered.complex.IsStrictlyGE N := ‹C.complex.IsStrictlyGE N›
  letI : D.toDoubleFiltered.complex.IsStrictlyGE M := ‹D.complex.IsStrictlyGE M›
  exact {
  complex := CochainTensor.complex C.complex D.complex
  hodge := (C.toDoubleFiltered.tensor D.toDoubleFiltered N M).hodge
  hodge_preserves := (C.toDoubleFiltered.tensor D.toDoubleFiltered N M).hodge_preserves }
theorem tensor_differentialStrict (N M : ℤ)
    [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hC : ∀ n p : ℤ, CodexAIGC.FilteredLinearMap.Strict
      ((C.complex.d n (n+1)).hom.baseChange ℂ) ((C.hodge n).step p) ((C.hodge (n+1)).step p))
    (hD : ∀ n p : ℤ, CodexAIGC.FilteredLinearMap.Strict
      ((D.complex.d n (n+1)).hom.baseChange ℂ) ((D.hodge n).step p) ((D.hodge (n+1)).step p))
    (n p : ℤ) : CodexAIGC.FilteredLinearMap.Strict
      (((C.tensor D N M).complex.d n (n+1)).hom.baseChange ℂ)
      (((C.tensor D N M).hodge n).step p) (((C.tensor D N M).hodge (n+1)).step p) := by
  letI : C.toDoubleFiltered.complex.IsStrictlyGE N := ‹C.complex.IsStrictlyGE N›
  letI : D.toDoubleFiltered.complex.IsStrictlyGE M := ‹D.complex.IsStrictlyGE M›
  exact C.toDoubleFiltered.tensorHodge_differentialStrict D.toDoubleFiltered N M hC hD n p
end HodgeFilteredRationalCochainComplex
end CodexAIGC.MixedHodge
