import CodexAIGCRationalHodgeTensorStrictness
import CodexAIGCUnfilteredCochainKunneth
import CodexAIGCRationalCochainTensor
noncomputable section
namespace CodexAIGC.MixedHodge.HodgeFilteredRationalCochainComplex
variable (C D : HodgeFilteredRationalCochainComplex.{0})
theorem tensor_boundedBelow (N M : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M] :
    (C.tensor D N M).complex.IsStrictlyGE (N+M) :=
  RationalCochainTensor.boundedBelow C.complex D.complex N M
theorem tensor_cohomology_finite (N M n : ℤ) [C.complex.IsStrictlyGE N] [D.complex.IsStrictlyGE M]
    (hC : ∀ i, FiniteDimensional ℚ (C.complex.homology i))
    (hD : ∀ j, FiniteDimensional ℚ (D.complex.homology j)) :
    FiniteDimensional ℚ ((C.tensor D N M).complex.homology n) :=
  CochainTensor.unfilteredTensorCohomology_finite C.complex D.complex N M n hC hD
end CodexAIGC.MixedHodge.HodgeFilteredRationalCochainComplex
