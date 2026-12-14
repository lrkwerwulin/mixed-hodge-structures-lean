import CodexAIGCRationalHodgeComplex
import CodexAIGCCochainTensorFiniteSum
import CodexAIGCUnfilteredCochainKunneth
import CodexAIGCPureFiniteSumMorphisms
import CodexAIGCPureTensorFiltration
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.RationalHodgeComplex
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {k l : ℤ} (H : RationalHodgeComplex.{0} k) (J : RationalHodgeComplex.{0} l)

def tensorCohomologyPairPure (n i : ℤ) :
    PureHodgeStructure (H.filtered.complex.homology i ⊗[ℚ]
      J.filtered.complex.homology (n-i)) (k+l+n) where
  hodge := ((H.cohomologyPure i).tensor (J.cohomologyPure (n-i))).hodge
  opposed := by
    convert ((H.cohomologyPure i).tensor (J.cohomologyPure (n-i))).opposed using 1; omega

variable (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance tensorTermsH_GE : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE N :=
  inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance tensorTermsJ_GE : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE M :=
  inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance tensorTermsH_zeroGE :
    (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex.IsStrictlyGE N :=
  CochainTensor.cohomologyZero_boundedBelow _ N
local instance tensorTermsJ_zeroGE :
    (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex.IsStrictlyGE M :=
  CochainTensor.cohomologyZero_boundedBelow _ M

omit [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M] in
local instance tensorCohomologyTerm_finite (n : ℤ) : FiniteDimensional ℚ
    ((CochainTensor.complex
      (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
      (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex).X n) := by
  obtain ⟨a,ha⟩ := H.isHodgeComplex.bounded_below
  obtain ⟨b,hb⟩ := J.isHodgeComplex.bounded_below
  letI := ha
  letI := hb
  letI : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE a := ha
  letI : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE b := hb
  letI : (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex.IsStrictlyGE a :=
    CochainTensor.cohomologyZero_boundedBelow _ a
  letI : (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex.IsStrictlyGE b :=
    CochainTensor.cohomologyZero_boundedBelow _ b
  exact CochainTensor.tensorTerm_finite _ _ a b n
    (fun i => H.isHodgeComplex.finite_cohomology i)
    (fun i => J.isHodgeComplex.finite_cohomology i)
/-- A finite same-weight direct sum of the actual rational cohomology tensor
factors. Purity is derived from the two input Hodge-complex purity axioms. -/
def finiteTensorCohomologyPure (n : ℤ) : PureHodgeStructure
    (⨁ i : CochainTensor.FiniteDegreeIndex N M n,
      H.filtered.complex.homology i.val ⊗[ℚ] J.filtered.complex.homology (n-i.val))
    (k+l+n) :=
  PureFiniteSums.directSumPure (fun i : CochainTensor.FiniteDegreeIndex N M n =>
    H.tensorCohomologyPairPure J n i.val)

/-- The actual term of the tensor of zero-differential cohomology complexes
inherits genuine rational purity via the finite-degree direct-sum isomorphism.
Identification with the induced tensor-complex cohomology F is a separate
canonical Künneth/scalar comparison theorem. -/
def tensorCohomologyTermPure (n : ℤ) : PureHodgeStructure
    ((CochainTensor.complex
      (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
      (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex).X n) (k+l+n) :=
  (H.finiteTensorCohomologyPure J N M n).transport
    (CochainTensor.finiteTermEquiv
      (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
      (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex N M n).symm
omit [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M] in
theorem finiteTensorCohomologyPure_hodge_step (n p : ℤ) :
    (H.finiteTensorCohomologyPure J N M n).hodge.step p =
      ⨆ i : CochainTensor.FiniteDegreeIndex N M n,
        (((H.cohomologyPure i.val).tensor (J.cohomologyPure (n-i.val))).hodge.step p).map
          ((DirectSum.lof ℚ (CochainTensor.FiniteDegreeIndex N M n)
            (fun i => H.filtered.complex.homology i.val ⊗[ℚ]
              J.filtered.complex.homology (n-i.val)) i).baseChange ℂ) := by
  exact PureFiniteSums.directSum_hodge_eq_iSup
    (fun i : CochainTensor.FiniteDegreeIndex N M n => H.tensorCohomologyPairPure J n i.val) p
end CodexAIGC.MixedHodge.RationalHodgeComplex