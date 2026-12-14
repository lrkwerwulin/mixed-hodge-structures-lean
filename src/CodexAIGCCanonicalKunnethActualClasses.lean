import CodexAIGCActualTensorCycleClasses
import CodexAIGCCohomologyZeroScalar
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge.CochainTensor
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : CochainComplex (ModuleCat.{u} K) ℤ)
variable (N M : ℤ) [C.IsStrictlyGE N] [D.IsStrictlyGE M]
local instance actualClassesC_GE : (triviallyBifiltered C).complex.IsStrictlyGE N := ‹C.IsStrictlyGE N›
local instance actualClassesD_GE : (triviallyBifiltered D).complex.IsStrictlyGE M := ‹D.IsStrictlyGE M›

theorem canonicalKunnethTermEquiv_actualTensorCycle (n i j : ℤ) (hij : i+j=n)
    (x : (WeightedCochainComplex.actualCochainWeighted C).cochainCycles i)
    (y : (WeightedCochainComplex.actualCochainWeighted D).cochainCycles j) :
    canonicalKunnethTermEquiv C D N M n
      (WeightedCochainComplex.actualCochainProjection (complex C D) n
        (actualTensorCycle C D n i j hij x y)) =
      (ιTensorObj (triviallyBifiltered C).cohomologyZeroComplex
        (triviallyBifiltered D).cohomologyZeroComplex i j n hij).hom
        (WeightedCochainComplex.actualCochainProjection C i x ⊗ₜ[K]
          WeightedCochainComplex.actualCochainProjection D j y) := by
  have h := canonicalKunnethTermEquiv_tensorCycle C D N M n i j hij x y
  rw [BifilteredCochainComplex.tensorCycle_class_eq_actual] at h
  simpa only [WeightedCochainComplex.cohomologyProjection_eq_actual] using! h
end CodexAIGC.MixedHodge.CochainTensor
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory Complexification
open scoped TensorProduct
variable (C : FilteredRationalCochainComplex.{0})

theorem rationalCohomologyProjection_eq_actual (n : ℤ) :
    C.cohomologyProjection n = WeightedCochainComplex.actualCochainProjection C.complex n := rfl

theorem scalarCohomologyEquiv_symm_projection_tmul (n : ℤ) (z : ℂ) (x : C.cochainCycles n) :
    (ActualCohomScalarF.scalarCohomologyEquiv C n).symm
      (z ⊗ₜ[ℚ] C.cohomologyProjection n x) =
      C.toComplexBifiltered.toWeightedCochainComplex.cohomologyProjection n
        (C.cyclesComplexEquiv n (z ⊗ₜ[ℚ] x)) := by
  have h := ActualCohomScalarF.scalarCohomology_projection_apply C n
    (C.cyclesComplexEquiv n (z ⊗ₜ[ℚ] x))
  simp only [LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul] at h
  rw [← h,LinearEquiv.symm_apply_apply]
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex