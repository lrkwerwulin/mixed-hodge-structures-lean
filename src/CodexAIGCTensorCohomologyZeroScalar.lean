import CodexAIGCCohomologyZeroScalar
import CodexAIGCZeroComplexFilteredHomology
import CodexAIGCBifilteredTensorIsoFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0})

def tensorCohomologyZeroScalarIso :
    C.cohomologyZeroFiltered.tensorComplexifiedComplex D.cohomologyZeroFiltered ≅
      CochainTensor.complex C.toComplexBifiltered.cohomologyZeroComplex
        D.toComplexBifiltered.cohomologyZeroComplex :=
  (C.cohomologyZeroFiltered.tensorScalarComplexIso D.cohomologyZeroFiltered) ≪≫
    CochainTensor.complexIso C.cohomologyZeroScalarIso D.cohomologyZeroScalarIso

def tensorCohomologyZeroScalarTermEquiv (n : ℤ) :
    Carrier ((CochainTensor.complex C.cohomologyZeroFiltered.complex
      D.cohomologyZeroFiltered.complex).X n) ≃ₗ[ℂ]
      (CochainTensor.complex C.toComplexBifiltered.cohomologyZeroComplex
        D.toComplexBifiltered.cohomologyZeroComplex).X n :=
  (Hom.isoApp (C.tensorCohomologyZeroScalarIso D) n).toLinearEquiv

theorem tensorCohomologyZeroScalarTermEquiv_generator (n i j : ℤ) (hij : i+j=n)
    (z : ℂ) (a : C.complex.homology i) (b : D.complex.homology j) :
    C.tensorCohomologyZeroScalarTermEquiv D n
      (z ⊗ₜ[ℚ] (ιTensorObj C.cohomologyZeroFiltered.complex
        D.cohomologyZeroFiltered.complex i j n hij).hom (a ⊗ₜ[ℚ] b)) =
      (ιTensorObj C.toComplexBifiltered.cohomologyZeroComplex
        D.toComplexBifiltered.cohomologyZeroComplex i j n hij).hom
        ((ActualCohomScalarF.scalarCohomologyEquiv C i).symm (z ⊗ₜ[ℚ] a) ⊗ₜ[ℂ]
          (ActualCohomScalarF.scalarCohomologyEquiv D j).symm (1 ⊗ₜ[ℚ] b)) := by
  change ((CochainTensor.complexIso C.cohomologyZeroScalarIso D.cohomologyZeroScalarIso).hom.f n).hom
    (C.cohomologyZeroFiltered.tensorScalarCoordinates D.cohomologyZeroFiltered n
      (z ⊗ₜ[ℚ] (ιTensorObj C.cohomologyZeroFiltered.complex
        D.cohomologyZeroFiltered.complex i j n hij).hom (a ⊗ₜ[ℚ] b))) = _
  rw [C.cohomologyZeroFiltered.tensorScalarCoordinates_generator D.cohomologyZeroFiltered n ⟨(i,j),hij⟩ z a b]
  rw [CochainTensor.complexIso_hom,CochainTensor.tensorHom_inclusion]
  simp only [TensorProduct.map_tmul]
  rfl

variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance tensorZeroCQ_GE : C.cohomologyZeroFiltered.complex.IsStrictlyGE N :=
  C.cohomologyZeroFiltered_isStrictlyGE N
local instance tensorZeroDQ_GE : D.cohomologyZeroFiltered.complex.IsStrictlyGE M :=
  D.cohomologyZeroFiltered_isStrictlyGE M
local instance tensorZeroCNative_GE : C.toComplexBifiltered.complex.IsStrictlyGE N :=
  C.complexified_boundedBelow N
local instance tensorZeroDNative_GE : D.toComplexBifiltered.complex.IsStrictlyGE M :=
  D.complexified_boundedBelow M
local instance tensorZeroCScalar_GE : C.cohomologyZeroFiltered.toComplexBifiltered.complex.IsStrictlyGE N :=
  C.cohomologyZeroFiltered.complexified_boundedBelow N
local instance tensorZeroDScalar_GE : D.cohomologyZeroFiltered.toComplexBifiltered.complex.IsStrictlyGE M :=
  D.cohomologyZeroFiltered.complexified_boundedBelow M
local instance tensorZeroCNativeZero_GE : C.toComplexBifiltered.cohomologyZeroBifiltered.complex.IsStrictlyGE N :=
  CochainTensor.cohomologyZero_boundedBelow _ N
local instance tensorZeroDNativeZero_GE : D.toComplexBifiltered.cohomologyZeroBifiltered.complex.IsStrictlyGE M :=
  CochainTensor.cohomologyZero_boundedBelow _ M

theorem tensorCohomologyZeroScalarTermEquiv_hodge (n p : ℤ) :
    ((C.cohomologyZeroFiltered.tensorHodge D.cohomologyZeroFiltered N M n).step p).map
      (C.tensorCohomologyZeroScalarTermEquiv D n).toLinearMap =
      (C.toComplexBifiltered.cohomologyZeroBifiltered.tensorFiltration
        D.toComplexBifiltered.cohomologyZeroBifiltered N M n).step p := by
  have h0 := C.cohomologyZeroFiltered.tensorNativeScalarIso_hodge D.cohomologyZeroFiltered N M n p
  have h1 := BifilteredCochainComplex.tensorComplexIso_hodge
    (C := C.cohomologyZeroFiltered.toComplexBifiltered)
    (D := D.cohomologyZeroFiltered.toComplexBifiltered)
    (C' := C.toComplexBifiltered.cohomologyZeroBifiltered)
    (D' := D.toComplexBifiltered.cohomologyZeroBifiltered)
    C.cohomologyZeroScalarIso D.cohomologyZeroScalarIso
    (C.cohomologyZeroScalarIso_hodge) (D.cohomologyZeroScalarIso_hodge) N M N M n p
  change ((C.cohomologyZeroFiltered.tensorHodge D.cohomologyZeroFiltered N M n).step p).map
    ((((CochainTensor.complexIso C.cohomologyZeroScalarIso D.cohomologyZeroScalarIso).hom.f n).hom).comp
      (C.cohomologyZeroFiltered.tensorScalarCoordinates D.cohomologyZeroFiltered n).toLinearMap) = _
  rw [Submodule.map_comp]
  have h0' : ((C.cohomologyZeroFiltered.tensorHodge D.cohomologyZeroFiltered N M n).step p).map
      (C.cohomologyZeroFiltered.tensorScalarCoordinates D.cohomologyZeroFiltered n).toLinearMap =
      (C.cohomologyZeroFiltered.toComplexBifiltered.tensorFiltration
        D.cohomologyZeroFiltered.toComplexBifiltered N M n).step p := by
    simpa only [] using! h0
  have hh := congrArg (fun P : Submodule ℂ
      ((CochainTensor.complex C.cohomologyZeroFiltered.complexifiedComplex
        D.cohomologyZeroFiltered.complexifiedComplex).X n) =>
      P.map (((CochainTensor.complexIso C.cohomologyZeroScalarIso D.cohomologyZeroScalarIso).hom.f n).hom)) h0'
  exact hh.trans (by simpa only [] using! h1)
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex