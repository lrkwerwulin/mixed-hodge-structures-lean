import CodexAIGCHodgeTensorTermActualFiltration
import CodexAIGCRationalFilteredKunneth
import CodexAIGCRationalHodgeTensorFinite
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.RationalHodgeComplex
open CategoryTheory Complexification
variable {k l : ℤ} (H : RationalHodgeComplex.{0} k) (J : RationalHodgeComplex.{0} l)
variable (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance HCTensorHR_GE : H.filtered.toDoubleFiltered.complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance HCTensorJR_GE : J.filtered.toDoubleFiltered.complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance HCTensorHF_GE : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance HCTensorJF_GE : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance HCTensorHZ_GE : H.filtered.toDoubleFiltered.cohomologyZeroFiltered.complex.IsStrictlyGE N := H.filtered.toDoubleFiltered.cohomologyZeroFiltered_isStrictlyGE N
local instance HCTensorJZ_GE : J.filtered.toDoubleFiltered.cohomologyZeroFiltered.complex.IsStrictlyGE M := J.filtered.toDoubleFiltered.cohomologyZeroFiltered_isStrictlyGE M
local instance HCTensorFinite (n : ℤ) : FiniteDimensional ℚ ((H.filtered.tensor J.filtered N M).complex.homology n) :=
  H.filtered.tensor_cohomology_finite J.filtered N M n H.isHodgeComplex.finite_cohomology J.isHodgeComplex.finite_cohomology
attribute [local instance] tensorCohomologyTerm_finite
/-- Purity of actual tensor cohomology is derived by the canonical filtered Künneth map. -/
theorem tensor_cohomology_isPure (n : ℤ) :
    IsPure (k+l+n) ((H.filtered.tensor J.filtered N M).cohomologyHodge n) := by
  letI : FiniteDimensional ℚ ((CochainTensor.complex H.filtered.complex J.filtered.complex).homology n) :=
    CochainTensor.unfilteredTensorCohomology_finite H.filtered.complex J.filtered.complex N M n
      H.isHodgeComplex.finite_cohomology J.isHodgeComplex.finite_cohomology
  let E := CochainTensor.canonicalKunnethTermEquiv H.filtered.complex J.filtered.complex N M n
  let P := (H.tensorCohomologyTermPure J N M n).transport E
  have hf (p : ℤ) : P.hodge.step p = ((H.filtered.tensor J.filtered N M).cohomologyHodge n).step p := by
    change (((H.tensorCohomologyTermPure J N M n).hodge.step p).comap
      (E.baseChange ℚ ℂ _ _).toLinearMap) = _
    rw [tensorCohomologyTermPure_hodge_actual]
    have he := H.filtered.toDoubleFiltered.canonicalKunneth_hodge J.filtered.toDoubleFiltered N M
      H.isHodgeComplex.strict_differential J.isHodgeComplex.strict_differential n p
    rw [← he]
    exact Submodule.comap_map_eq_of_injective (E.baseChange ℚ ℂ _ _).injective _
  intro p
  have hp := P.opposed p
  rw [hf,hf] at hp
  exact hp
/-- Source 3.20(2), rational identity-comparison Hodge-complex tensor. All output HC axioms are derived. -/
def tensor : RationalHodgeComplex.{0} (k+l) where
  filtered := H.filtered.tensor J.filtered N M
  isHodgeComplex := {
    bounded_below := ⟨N+M,H.filtered.tensor_boundedBelow J.filtered N M⟩
    finite_cohomology := fun n => H.filtered.tensor_cohomology_finite J.filtered N M n
      H.isHodgeComplex.finite_cohomology J.isHodgeComplex.finite_cohomology
    strict_differential := H.filtered.tensor_differentialStrict J.filtered N M
      H.isHodgeComplex.strict_differential J.isHodgeComplex.strict_differential
    pure_cohomology := H.tensor_cohomology_isPure J N M }
end CodexAIGC.MixedHodge.RationalHodgeComplex