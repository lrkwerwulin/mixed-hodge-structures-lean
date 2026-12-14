import CodexAIGCKunnethClassExt
import CodexAIGCCochainProjectionIndependence
import CodexAIGCActualTensorCycleClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
namespace CodexAIGC.MixedHodge.BifilteredCochainComplex
open CategoryTheory HomologicalComplex
open scoped TensorProduct
variable {K : Type u} [Field K] (C D : BifilteredCochainComplex.{u} K)
variable (hC : C.DifferentialStrict) (hD : D.DifferentialStrict)
variable (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]

local instance canonicalFilteredC_GE : (CochainTensor.triviallyBifiltered C.complex).complex.IsStrictlyGE N :=
  inferInstanceAs (C.complex.IsStrictlyGE N)
local instance canonicalFilteredD_GE : (CochainTensor.triviallyBifiltered D.complex).complex.IsStrictlyGE M :=
  inferInstanceAs (D.complex.IsStrictlyGE M)

theorem filteredKunnethTermEquiv_trivial_tensorCycle (n i j : ℤ) (hij : i+j=n)
    (x : (CochainTensor.triviallyBifiltered C.complex).toWeightedCochainComplex.cochainCycles i)
    (y : (CochainTensor.triviallyBifiltered D.complex).toWeightedCochainComplex.cochainCycles j) :
    C.filteredKunnethTermEquiv D hC hD N M n
      (((CochainTensor.triviallyBifiltered C.complex).tensor
        (CochainTensor.triviallyBifiltered D.complex) N M).toWeightedCochainComplex.cohomologyProjection n
        ((CochainTensor.triviallyBifiltered C.complex).tensorCycle
          (CochainTensor.triviallyBifiltered D.complex) N M n i j hij x y)) =
      (ιTensorObj (CochainTensor.triviallyBifiltered C.complex).cohomologyZeroComplex
        (CochainTensor.triviallyBifiltered D.complex).cohomologyZeroComplex i j n hij).hom
        ((CochainTensor.triviallyBifiltered C.complex).toWeightedCochainComplex.cohomologyProjection i x ⊗ₜ[K]
          (CochainTensor.triviallyBifiltered D.complex).toWeightedCochainComplex.cohomologyProjection j y) := by
  have hf := C.filteredKunnethTermEquiv_tensorCycle D hC hD N M n i j hij x y
  rw [tensorCycle_class_eq_actual] at hf
  rw [tensorCycle_class_eq_actual]
  simp only [WeightedCochainComplex.cohomologyProjection_eq_actual] at hf ⊢
  exact hf

/-- Filtered sections give the canonical unfiltered Künneth map. -/
theorem filteredKunnethTermEquiv_eq_canonical (n : ℤ) :
    (C.filteredKunnethTermEquiv D hC hD N M n).toLinearMap =
      (CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap := by
  apply CochainTensor.canonicalKunnethTermEquiv_unique C.complex D.complex N M n
  exact C.filteredKunnethTermEquiv_trivial_tensorCycle D hC hD N M n
end CodexAIGC.MixedHodge.BifilteredCochainComplex