import CodexAIGCHodgeTensorTermHodgeImages
import CodexAIGCCohomologyZeroScalar
import CodexAIGCRationalTensorHodgeImages
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalHodgeComplex
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {k l : ℤ} (H : RationalHodgeComplex.{0} k) (J : RationalHodgeComplex.{0} l)
variable (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance actualTermH_GE : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance actualTermJ_GE : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance actualTermH_zeroGE : (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex.IsStrictlyGE N := CochainTensor.cohomologyZero_boundedBelow _ N
local instance actualTermJ_zeroGE : (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex.IsStrictlyGE M := CochainTensor.cohomologyZero_boundedBelow _ M
local instance actualR_H_GE : H.filtered.toDoubleFiltered.complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance actualR_J_GE : J.filtered.toDoubleFiltered.complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance actualR_H_zeroGE : H.filtered.toDoubleFiltered.cohomologyZeroFiltered.complex.IsStrictlyGE N := H.filtered.toDoubleFiltered.cohomologyZeroFiltered_isStrictlyGE N
local instance actualR_J_zeroGE : J.filtered.toDoubleFiltered.cohomologyZeroFiltered.complex.IsStrictlyGE M := J.filtered.toDoubleFiltered.cohomologyZeroFiltered_isStrictlyGE M
attribute [local instance] tensorCohomologyTerm_finite
/-- The genuine derived pure cohomology-tensor structure has the actual tensor-complex Hodge filtration. -/
theorem tensorCohomologyTermPure_hodge_actual (n p : ℤ) :
    (H.tensorCohomologyTermPure J N M n).hodge.step p =
      (H.filtered.toDoubleFiltered.cohomologyZeroFiltered.tensorHodge
        J.filtered.toDoubleFiltered.cohomologyZeroFiltered N M n).step p := by
  rw [tensorCohomologyTermPure_hodge_images,
    FilteredRationalCochainComplex.tensorHodge_step_images]
  congr 1
  funext i
  rw [PureHodgeStructure.tensor_hodge_step,Submodule.map_iSup]
  change (⨆ a : ℤ, ((tensorSubspace ((H.cohomologyPure i).hodge.step a)
    ((J.cohomologyPure (n-i)).hodge.step (p-a))).map
    tensorComplexificationEquiv.symm.toLinearMap).map _) = _
  simp only [← Submodule.map_comp]
  rw [← Submodule.map_iSup]
  rfl
end CodexAIGC.MixedHodge.RationalHodgeComplex