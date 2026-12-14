import CodexAIGCRationalTensorCohomologyScalar
import CodexAIGCUnfilteredCochainKunneth
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
variable (C : FilteredRationalCochainComplex.{0})

/-- The actual rational cohomology objects with zero differential and the
actual induced complex Hodge filtration; no purity is assumed. -/
def cohomologyZeroFiltered : FilteredRationalCochainComplex.{0} where
  complex := (CochainTensor.triviallyBifiltered C.complex).cohomologyZeroComplex
  weight _ := IncreasingFiltration.concentrated 0
  weight_preserves := by
    intro i j a
    change Submodule.map (0 : C.complex.homology i →ₗ[ℚ] C.complex.homology j) _ ≤ _
    simp
  hodge n := C.cohomologyHodge n
  hodge_preserves := by
    intro i j p
    change Submodule.map ((0 : C.complex.homology i →ₗ[ℚ] C.complex.homology j).baseChange ℂ) _ ≤ _
    rw [LinearMap.baseChange_zero,Submodule.map_zero]
    exact bot_le

/-- The canonical exact scalar-extension cohomology comparison is an actual
chain isomorphism of the zero-differential cohomology complexes. -/
def cohomologyZeroScalarIso : C.cohomologyZeroFiltered.complexifiedComplex ≅
    C.toComplexBifiltered.cohomologyZeroComplex :=
  Hom.isoOfComponents
    (fun n => (ActualCohomScalarF.scalarCohomologyEquiv C n).symm.toModuleIso)
    (by
      intro i j hij
      simp [cohomologyZeroFiltered,complexifiedComplex,
        BifilteredCochainComplex.cohomologyZeroComplex])

theorem cohomologyZeroScalarIso_hodge (n p : ℤ) :
    ((C.cohomologyZeroFiltered.hodge n).step p).map
      ((C.cohomologyZeroScalarIso.hom.f n).hom) =
      (C.toComplexBifiltered.cohomologyFiltration n).step p := by
  have h := ActualCohomScalarF.scalarCohomology_hodge_step C n p
  exact (Submodule.map_symm_eq_iff (ActualCohomScalarF.scalarCohomologyEquiv C n)).mpr h

theorem cohomologyZeroFiltered_isStrictlyGE (N : ℤ) [C.complex.IsStrictlyGE N] :
    C.cohomologyZeroFiltered.complex.IsStrictlyGE N := by
  letI : (CochainTensor.triviallyBifiltered C.complex).complex.IsStrictlyGE N :=
    inferInstanceAs (C.complex.IsStrictlyGE N)
  exact CochainTensor.cohomologyZero_boundedBelow _ N
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex