import CodexAIGCRationalFilteredTensor
import CodexAIGCBifilteredCohomologyTransport
import CodexAIGCActualCohomScalarCanonicalComparison
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance tensorScalarC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N :=
  C.complexified_boundedBelow N
local instance tensorScalarD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M :=
  D.complexified_boundedBelow M

def tensorNativeScalarIso : (C.tensor D N M).toComplexBifiltered.complex ≅
    (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).complex :=
  C.tensorScalarComplexIso D

theorem tensorNativeScalarIso_hodge (n p : ℤ) :
    (((C.tensor D N M).toComplexBifiltered.filtration n).step p).map
      ((C.tensorNativeScalarIso D N M).hom.f n).hom =
      ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).step p := by
  change ((((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).filtration n).step p).comap
      (C.tensorScalarCoordinates D n).toLinearMap).map
        (C.tensorScalarCoordinates D n).toLinearMap = _
  exact Submodule.map_comap_eq_of_surjective (C.tensorScalarCoordinates D n).surjective _

def tensorNativeScalarCohomologyEquiv (n : ℤ) :
    (C.tensor D N M).toComplexBifiltered.complex.homology n ≃ₗ[ℂ]
      (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).complex.homology n :=
  BifilteredCochainComplex.homologyIsoLinearEquiv (C.tensorNativeScalarIso D N M) n

theorem tensorNativeScalarCohomologyEquiv_hodge (n p : ℤ) :
    (((C.tensor D N M).toComplexBifiltered.cohomologyFiltration n).step p).map
      (C.tensorNativeScalarCohomologyEquiv D N M n).toLinearMap =
      ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).cohomologyFiltration n).step p :=
  BifilteredCochainComplex.homologyIsoLinearEquiv_filtration
    (C.tensorNativeScalarIso D N M) (C.tensorNativeScalarIso_hodge D N M) n p

def tensorScalarCohomologyEquiv (n : ℤ) :
    Carrier ((C.tensor D N M).complex.homology n) ≃ₗ[ℂ]
      (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).complex.homology n :=
  (ActualCohomScalarF.scalarCohomologyEquiv (C.tensor D N M) n).symm.trans
    (C.tensorNativeScalarCohomologyEquiv D N M n)

theorem tensorScalarCohomologyEquiv_hodge (n p : ℤ) :
    (((C.tensor D N M).cohomologyHodge n).step p).map
      (C.tensorScalarCohomologyEquiv D N M n).toLinearMap =
      ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).cohomologyFiltration n).step p := by
  have h := ActualCohomScalarF.scalarCohomology_hodge_step (C.tensor D N M) n p
  have hi := (Submodule.map_symm_eq_iff
    (ActualCohomScalarF.scalarCohomologyEquiv (C.tensor D N M) n)).mpr h
  change (((C.tensor D N M).cohomologyHodge n).step p).map
    ((C.tensorNativeScalarCohomologyEquiv D N M n).toLinearMap.comp
      (ActualCohomScalarF.scalarCohomologyEquiv (C.tensor D N M) n).symm.toLinearMap) = _
  rw [Submodule.map_comp,hi]
  exact C.tensorNativeScalarCohomologyEquiv_hodge D N M n p
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex
