import CodexAIGCTensorScalarCycleClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance scalarProductC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N :=
  C.complexified_boundedBelow N
local instance scalarProductD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M :=
  D.complexified_boundedBelow M

def tensorRationalCycle (n i j : ℤ) (hij : i+j=n)
    (x : C.cochainCycles i) (y : D.cochainCycles j) : (C.tensor D N M).cochainCycles n :=
  CochainTensor.actualTensorCycle C.complex D.complex n i j hij x y

theorem tensorScalarCyclesMap_tensorCycle (n i j : ℤ) (hij : i+j=n) (z : ℂ)
    (x : C.cochainCycles i) (y : D.cochainCycles j) :
    C.tensorScalarCyclesMap D N M n (z ⊗ₜ[ℚ] C.tensorRationalCycle D N M n i j hij x y) =
      C.toComplexBifiltered.tensorCycle D.toComplexBifiltered N M n i j hij
        (C.cyclesComplexEquiv i (z ⊗ₜ[ℚ] x)) (D.cyclesComplexEquiv j (1 ⊗ₜ[ℚ] y)) := by
  apply Subtype.ext
  change C.tensorScalarCoordinates D n
    (((C.tensor D N M).cyclesComplexEquiv n (z ⊗ₜ[ℚ] C.tensorRationalCycle D N M n i j hij x y)).val) =
      (ιTensorObj C.complexifiedComplex D.complexifiedComplex i j n hij).hom
        ((C.cyclesComplexEquiv i (z ⊗ₜ[ℚ] x)).val ⊗ₜ[ℂ]
          (D.cyclesComplexEquiv j (1 ⊗ₜ[ℚ] y)).val)
  rw [(C.tensor D N M).cyclesComplexEquiv_coe,C.cyclesComplexEquiv_coe,D.cyclesComplexEquiv_coe]
  simp only [LinearMap.baseChange_tmul]
  exact C.tensorScalarCoordinates_generator D n ⟨(i,j),hij⟩ z x.val y.val

/-- Canonical Q-to-C tensor cohomology comparison on the actual products of
rational cycle classes. This is the generator square for scalar Künneth. -/
theorem tensorScalarCohomologyEquiv_tensorCycle (n i j : ℤ) (hij : i+j=n) (z : ℂ)
    (x : C.cochainCycles i) (y : D.cochainCycles j) :
    C.tensorScalarCohomologyEquiv D N M n
      (z ⊗ₜ[ℚ] (C.tensor D N M).cohomologyProjection n
        (C.tensorRationalCycle D N M n i j hij x y)) =
      (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).toWeightedCochainComplex.cohomologyProjection n
        (C.toComplexBifiltered.tensorCycle D.toComplexBifiltered N M n i j hij
          (C.cyclesComplexEquiv i (z ⊗ₜ[ℚ] x)) (D.cyclesComplexEquiv j (1 ⊗ₜ[ℚ] y))) := by
  have h := LinearMap.congr_fun (C.tensorScalarCohomologyEquiv_projection D N M n)
    (z ⊗ₜ[ℚ] C.tensorRationalCycle D N M n i j hij x y)
  simpa only [LinearMap.comp_apply,LinearMap.baseChange_tmul,tensorScalarCyclesMap_tensorCycle,LinearEquiv.coe_coe] using! h
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex