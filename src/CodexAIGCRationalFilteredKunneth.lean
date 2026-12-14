import CodexAIGCKunnethScalarCompatibility
import CodexAIGCFilteredKunnethCanonical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance rationalKunnethC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance rationalKunnethD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance rationalKunnethCQ_GE : C.cohomologyZeroFiltered.complex.IsStrictlyGE N := C.cohomologyZeroFiltered_isStrictlyGE N
local instance rationalKunnethDQ_GE : D.cohomologyZeroFiltered.complex.IsStrictlyGE M := D.cohomologyZeroFiltered_isStrictlyGE M
local instance rationalKunnethCC_GE : C.complexifiedComplex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance rationalKunnethDC_GE : D.complexifiedComplex.IsStrictlyGE M := D.complexified_boundedBelow M
/-- The canonical rational Künneth map preserves the actual induced Hodge filtration exactly. -/
theorem canonicalKunneth_hodge (hC : C.toComplexBifiltered.DifferentialStrict)
    (hD : D.toComplexBifiltered.DifferentialStrict) (n p : ℤ) :
    (((C.tensor D N M).cohomologyHodge n).step p).map
      ((CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap.baseChange ℂ) =
    (C.cohomologyZeroFiltered.tensorHodge D.cohomologyZeroFiltered N M n).step p := by
  let E := CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n
  let A := C.tensorScalarCohomologyEquiv D N M n
  let B := C.tensorCohomologyZeroScalarTermEquiv D n
  let T := CochainTensor.canonicalKunnethTermEquiv C.complexifiedComplex D.complexifiedComplex N M n
  apply (Submodule.orderIsoMapComap B).injective
  change ((((C.tensor D N M).cohomologyHodge n).step p).map (E.toLinearMap.baseChange ℂ)).map B.toLinearMap = _
  rw [← Submodule.map_comp]
  have sq := C.canonicalKunneth_scalar_square D N M n
  change T.toLinearMap.comp A.toLinearMap = B.toLinearMap.comp (E.toLinearMap.baseChange ℂ) at sq
  rw [← sq,Submodule.map_comp]
  have ha := C.tensorScalarCohomologyEquiv_hodge D N M n p
  change (((C.tensor D N M).cohomologyHodge n).step p).map A.toLinearMap = _ at ha
  rw [ha]
  have ht := C.toComplexBifiltered.filteredKunnethTermEquiv_filtration D.toComplexBifiltered hC hD N M n p
  rw [C.toComplexBifiltered.filteredKunnethTermEquiv_eq_canonical D.toComplexBifiltered hC hD N M n] at ht
  have hb := C.tensorCohomologyZeroScalarTermEquiv_hodge D N M n p
  exact (show _ = _ from by simpa only [] using! ht).trans (by simpa only [] using! hb.symm)
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex