import CodexAIGCHodgeTensorTermFiltration
import CodexAIGCRationalTensorHodgeImages
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalHodgeComplex
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {k l : ℤ} (H : RationalHodgeComplex.{0} k) (J : RationalHodgeComplex.{0} l)
variable (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance imagesH_GE : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance imagesJ_GE : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance imagesH_zeroGE : (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex.IsStrictlyGE N := CochainTensor.cohomologyZero_boundedBelow _ N
local instance imagesJ_zeroGE : (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex.IsStrictlyGE M := CochainTensor.cohomologyZero_boundedBelow _ M
attribute [local instance] tensorCohomologyTerm_finite
/-- The finite sum is the unrestricted actual tensor inclusion sum: lower bounds force all omitted maps to vanish. -/
theorem tensorCohomologyTermPure_hodge_images (n p : ℤ) :
    (H.tensorCohomologyTermPure J N M n).hodge.step p =
      ⨆ i : ℤ,
        (((H.cohomologyPure i).tensor (J.cohomologyPure (n-i))).hodge.step p).map
          ((CochainTensor.inclusion
            (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
            (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex n i).hom.baseChange ℂ) := by
  classical
  rw [tensorCohomologyTermPure_hodge_finite]
  apply le_antisymm
  · exact iSup_le fun i => le_iSup_of_le i.val le_rfl
  · refine iSup_le fun i => ?_
    by_cases hi : i ∈ Finset.Icc N (n-M)
    · exact le_iSup_of_le (⟨i,hi⟩ : CochainTensor.FiniteDegreeIndex N M n) le_rfl
    · have hz := CochainTensor.inclusion_zero_outside
        (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
        (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex N M n i hi
      rw [hz]
      simp
end CodexAIGC.MixedHodge.RationalHodgeComplex