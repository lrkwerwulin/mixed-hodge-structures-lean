import CodexAIGCRationalTensorCohomologyScalar
import CodexAIGCActualTensorCycleClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance scalarCyclesC_GE : C.toComplexBifiltered.complex.IsStrictlyGE N :=
  C.complexified_boundedBelow N
local instance scalarCyclesD_GE : D.toComplexBifiltered.complex.IsStrictlyGE M :=
  D.complexified_boundedBelow M

def tensorScalarCyclesMap (n : ℤ) : Carrier ((C.tensor D N M).cochainCycles n) →ₗ[ℂ]
    (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).toWeightedCochainComplex.cochainCycles n :=
  ((WeightedCochainComplex.unfilteredMap (C.tensorNativeScalarIso D N M).hom).cochainCyclesLinear n).comp
    ((C.tensor D N M).cyclesComplexEquiv n).toLinearMap

theorem tensorNativeScalarCohomologyEquiv_projection (n : ℤ) :
    (C.tensorNativeScalarCohomologyEquiv D N M n).toLinearMap.comp
      ((C.tensor D N M).toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n) =
    ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).toWeightedCochainComplex.cohomologyProjection n).comp
      ((WeightedCochainComplex.unfilteredMap (C.tensorNativeScalarIso D N M).hom).cochainCyclesLinear n) := by
  change (HomologicalComplex.homologyMap (C.tensorNativeScalarIso D N M).hom n).hom.comp _ = _
  exact WeightedCochainComplex.actualHomologyMap_projection
    (C := (C.tensor D N M).toComplexBifiltered.toWeightedCochainComplex)
    (D := (C.toComplexBifiltered.tensor D.toComplexBifiltered N M).toWeightedCochainComplex)
    (C.tensorNativeScalarIso D N M).hom n

/-- The canonical scalar tensor homology comparison commutes with the actual
rational-cycle quotient projection, on all complexified cycles. -/
theorem tensorScalarCohomologyEquiv_projection (n : ℤ) :
    (C.tensorScalarCohomologyEquiv D N M n).toLinearMap.comp
      (((C.tensor D N M).cohomologyProjection n).baseChange ℂ) =
    ((C.toComplexBifiltered.tensor D.toComplexBifiltered N M).toWeightedCochainComplex.cohomologyProjection n).comp
      (C.tensorScalarCyclesMap D N M n) := by
  apply LinearMap.ext
  intro u
  have hs := ActualCohomScalarF.scalarCohomology_projection_apply (C.tensor D N M) n
    ((C.tensor D N M).cyclesComplexEquiv n u)
  simp only [LinearEquiv.symm_apply_apply] at hs
  change C.tensorNativeScalarCohomologyEquiv D N M n
    ((ActualCohomScalarF.scalarCohomologyEquiv (C.tensor D N M) n).symm
      (((C.tensor D N M).cohomologyProjection n).baseChange ℂ u)) = _
  rw [← hs,LinearEquiv.symm_apply_apply]
  exact LinearMap.congr_fun (C.tensorNativeScalarCohomologyEquiv_projection D N M n)
    ((C.tensor D N M).cyclesComplexEquiv n u)
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex