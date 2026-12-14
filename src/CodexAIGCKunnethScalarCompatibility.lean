import CodexAIGCTensorScalarProductCycles
import CodexAIGCTensorCohomologyZeroScalar
import CodexAIGCCanonicalKunnethActualClasses
import CodexAIGCKunnethClassExt
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.FilteredRationalCochainComplex
open CategoryTheory HomologicalComplex Complexification
open scoped TensorProduct
variable (C D : FilteredRationalCochainComplex.{0}) (N M : ℤ)
  [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
local instance scalarKunnethC_GE : C.complexifiedComplex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance scalarKunnethD_GE : D.complexifiedComplex.IsStrictlyGE M := D.complexified_boundedBelow M
local instance scalarKunnethCQ_GE : (CochainTensor.triviallyBifiltered C.complex).complex.IsStrictlyGE N :=
  inferInstanceAs (C.complex.IsStrictlyGE N)
local instance scalarKunnethDQ_GE : (CochainTensor.triviallyBifiltered D.complex).complex.IsStrictlyGE M :=
  inferInstanceAs (D.complex.IsStrictlyGE M)
local instance scalarKunnethCN_GE : C.toComplexBifiltered.complex.IsStrictlyGE N := C.complexified_boundedBelow N
local instance scalarKunnethDN_GE : D.toComplexBifiltered.complex.IsStrictlyGE M := D.complexified_boundedBelow M

/-- The canonical rational Künneth map actually commutes with exact scalar
extension, the actual tensor scalar chain isomorphism, and canonical
cohomology scalar comparison. No strictness or purity hypothesis is needed. -/
theorem canonicalKunneth_scalar_square (n : ℤ) :
    (CochainTensor.canonicalKunnethTermEquiv C.complexifiedComplex D.complexifiedComplex N M n).toLinearMap.comp
      (C.tensorScalarCohomologyEquiv D N M n).toLinearMap =
    (C.tensorCohomologyZeroScalarTermEquiv D n).toLinearMap.comp
      ((CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap.baseChange ℂ) := by
  let L := (CochainTensor.canonicalKunnethTermEquiv C.complexifiedComplex D.complexifiedComplex N M n).toLinearMap.comp
      (C.tensorScalarCohomologyEquiv D N M n).toLinearMap
  let R := (C.tensorCohomologyZeroScalarTermEquiv D n).toLinearMap.comp
      ((CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap.baseChange ℂ)
  let T := ((CochainTensor.complex (CochainTensor.triviallyBifiltered C.complexifiedComplex).cohomologyZeroComplex (CochainTensor.triviallyBifiltered D.complexifiedComplex).cohomologyZeroComplex).X n)
  letI : Module ℚ T := Module.compHom T (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ T := IsScalarTower.of_compHom ℚ ℂ T
  let U := ((CochainTensor.complex C.toComplexBifiltered.cohomologyZeroComplex D.toComplexBifiltered.cohomologyZeroComplex).X n)
  letI : Module ℚ U := Module.compHom U (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ U := IsScalarTower.of_compHom ℚ ℂ U
  have ht : ∀ z : ℂ, (L.restrictScalars ℚ).comp
      (TensorProduct.mk ℚ ℂ ((CochainTensor.complex C.complex D.complex).homology n) z) =
      (R.restrictScalars ℚ).comp
      (TensorProduct.mk ℚ ℂ ((CochainTensor.complex C.complex D.complex).homology n) z) := by
    intro z
    apply CochainTensor.tensorCycleClasses_ext C.complex D.complex N M n
    intro i j hij x y
    change CochainTensor.canonicalKunnethTermEquiv C.complexifiedComplex D.complexifiedComplex N M n
        (C.tensorScalarCohomologyEquiv D N M n
          (z ⊗ₜ[ℚ] (((CochainTensor.triviallyBifiltered C.complex).tensor
            (CochainTensor.triviallyBifiltered D.complex) N M).toWeightedCochainComplex.cohomologyProjection n
            ((CochainTensor.triviallyBifiltered C.complex).tensorCycle
              (CochainTensor.triviallyBifiltered D.complex) N M n i j hij x y)))) =
      C.tensorCohomologyZeroScalarTermEquiv D n
        (((CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap.baseChange ℂ)
          (z ⊗ₜ[ℚ] (((CochainTensor.triviallyBifiltered C.complex).tensor
            (CochainTensor.triviallyBifiltered D.complex) N M).toWeightedCochainComplex.cohomologyProjection n
            ((CochainTensor.triviallyBifiltered C.complex).tensorCycle
              (CochainTensor.triviallyBifiltered D.complex) N M n i j hij x y))))
    rw [BifilteredCochainComplex.tensorCycle_class_eq_actual]
    have hp := C.tensorScalarCohomologyEquiv_tensorCycle D N M n i j hij z x y
    rw [rationalCohomologyProjection_eq_actual] at hp
    change C.tensorScalarCohomologyEquiv D N M n
      (z ⊗ₜ[ℚ] WeightedCochainComplex.actualCochainProjection (CochainTensor.complex C.complex D.complex) n
        (CochainTensor.actualTensorCycle C.complex D.complex n i j hij x y)) = _ at hp
    change CochainTensor.canonicalKunnethTermEquiv C.complexifiedComplex D.complexifiedComplex N M n
      (C.tensorScalarCohomologyEquiv D N M n (z ⊗ₜ[ℚ] WeightedCochainComplex.actualCochainProjection
        (CochainTensor.complex C.complex D.complex) n (CochainTensor.actualTensorCycle C.complex D.complex n i j hij x y))) =
      C.tensorCohomologyZeroScalarTermEquiv D n
        (((CochainTensor.canonicalKunnethTermEquiv C.complex D.complex N M n).toLinearMap.baseChange ℂ)
          (z ⊗ₜ[ℚ] WeightedCochainComplex.actualCochainProjection (CochainTensor.complex C.complex D.complex) n
            (CochainTensor.actualTensorCycle C.complex D.complex n i j hij x y)))
    rw [hp,BifilteredCochainComplex.tensorCycle_class_eq_actual]
    erw [CochainTensor.canonicalKunnethTermEquiv_actualTensorCycle]
    rw [LinearMap.baseChange_tmul]
    erw [CochainTensor.canonicalKunnethTermEquiv_actualTensorCycle]
    erw [tensorCohomologyZeroScalarTermEquiv_generator]
    have hc := C.scalarCohomologyEquiv_symm_projection_tmul i z x
    have hd := D.scalarCohomologyEquiv_symm_projection_tmul j 1 y
    rw [rationalCohomologyProjection_eq_actual,WeightedCochainComplex.cohomologyProjection_eq_actual] at hc hd
    erw [hc,hd]
    rfl
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (·+·) ha hb
  | tmul z a => exact LinearMap.congr_fun (ht z) a
end CodexAIGC.MixedHodge.FilteredRationalCochainComplex