import CodexAIGCZeroComplexFilteredHomology
import CodexAIGCBifilteredTensorMaps
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)

def cohomologyTensorBifiltered (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    BifilteredCochainComplex.{u} K := by
  letI : C.cohomologyZeroBifiltered.complex.IsStrictlyGE N := CochainTensor.cohomologyZero_boundedBelow C N
  letI : D.cohomologyZeroBifiltered.complex.IsStrictlyGE M := CochainTensor.cohomologyZero_boundedBelow D M
  exact C.cohomologyZeroBifiltered.tensor D.cohomologyZeroBifiltered N M

def tensorCohomologyComparison (hC : C.DifferentialStrict) (hD : D.DifferentialStrict) (n : ℤ) :
    (CochainTensor.complex C.complex D.complex).homology n ≃ₗ[K]
      (CochainTensor.complex C.cohomologyZeroComplex D.cohomologyZeroComplex).homology n :=
  ((CochainTensor.cohomologyTensorHomotopyEquiv C D hC hD).toHomologyIso n).toLinearEquiv

theorem tensorCohomologyComparison_filtration (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
    (N M n p : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (((C.tensor D N M).cohomologyFiltration n).step p).map
      (C.tensorCohomologyComparison D hC hD n).toLinearMap =
        (((C.cohomologyTensorBifiltered D N M).cohomologyFiltration n).step p) := by
  letI : C.cohomologyZeroBifiltered.complex.IsStrictlyGE N := CochainTensor.cohomologyZero_boundedBelow C N
  letI : D.cohomologyZeroBifiltered.complex.IsStrictlyGE M := CochainTensor.cohomologyZero_boundedBelow D M
  have hforward := actualHomologyMap_preserves
    (C := C.tensor D N M) (D := C.cohomologyTensorBifiltered D N M)
    (HomologicalComplex.tensorHom (C.retractionChainMap hC) (D.retractionChainMap hD))
    (fun n p => tensorHom_preserves (C := C) (D := D)
      (C' := C.cohomologyZeroBifiltered) (D' := D.cohomologyZeroBifiltered)
      _ _ (C.cohomologyRetraction_preserves hC)
      (D.cohomologyRetraction_preserves hD) N M N M n p) n p
  have hback := actualHomologyMap_preserves
    (C := C.cohomologyTensorBifiltered D N M) (D := C.tensor D N M)
    (HomologicalComplex.tensorHom C.inclusionChainMap D.inclusionChainMap)
    (fun n p => tensorHom_preserves (C := C.cohomologyZeroBifiltered)
      (D := D.cohomologyZeroBifiltered) (C' := C) (D' := D)
      _ _ C.cohomologyInclusion_preserves
      D.cohomologyInclusion_preserves N M N M n p) n p
  apply le_antisymm hforward
  intro y hy
  let e := C.tensorCohomologyComparison D hC hD n
  refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
  exact hback ⟨y,hy,rfl⟩

def filteredKunnethTermEquiv (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
    (N M n : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (CochainTensor.complex C.complex D.complex).homology n ≃ₗ[K]
      (CochainTensor.complex C.cohomologyZeroComplex D.cohomologyZeroComplex).X n :=
  (C.tensorCohomologyComparison D hC hD n).trans
    ((C.cohomologyTensorBifiltered D N M).zeroFilteredHomologyEquiv
      (CochainTensor.tensor_d_eq_zero _ _ (fun _ _ => rfl) (fun _ _ => rfl)) n)

theorem filteredKunnethTermEquiv_filtration (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
    (N M n p : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (((C.tensor D N M).cohomologyFiltration n).step p).map
      (C.filteredKunnethTermEquiv D hC hD N M n).toLinearMap =
        ((C.cohomologyTensorBifiltered D N M).filtration n).step p := by
  let e := C.tensorCohomologyComparison D hC hD n
  let z := (C.cohomologyTensorBifiltered D N M).zeroFilteredHomologyEquiv
    (CochainTensor.tensor_d_eq_zero _ _ (fun _ _ => rfl) (fun _ _ => rfl)) n
  change Submodule.map (z.toLinearMap.comp e.toLinearMap) _ = _
  rw [Submodule.map_comp e.toLinearMap z.toLinearMap]
  rw [C.tensorCohomologyComparison_filtration D hC hD N M n p]
  exact (C.cohomologyTensorBifiltered D N M).zeroFilteredHomologyEquiv_filtration _ n p
end CodexAIGC.MixedHodge.BifilteredCochainComplex


