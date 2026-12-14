import CodexAIGCHodgeComplexTensor
import CodexAIGCTensorGradedFiniteSupport
import CodexAIGCDirectSumFiniteSupport
import CodexAIGCCochainDirectSumCohomology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex
open CategoryTheory Complexification
open scoped DirectSum
variable (H J : NormalizedRationalMixedHodgeComplex.{0}) (N M : ℤ)
  [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance sumGrH_GE (a : ℤ) : (H.filtered.weightGraded a).IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance sumGrJ_GE (a : ℤ) : (J.filtered.weightGraded a).IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance
local instance sumGrHF_GE (a : ℤ) : (H.weightGradedHodgeComplex a).filtered.complex.IsStrictlyGE N := H.filtered.weightGraded_isStrictlyGE a N inferInstance
local instance sumGrJF_GE (a : ℤ) : (J.weightGradedHodgeComplex a).filtered.complex.IsStrictlyGE M := J.filtered.weightGraded_isStrictlyGE a M inferInstance

def tensorGradedFamily (m a : ℤ) : CochainComplex (ModuleCat ℚ) ℤ :=
  CochainTensor.complex (H.filtered.weightGraded a) (J.filtered.weightGraded (m-a))
omit [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M] in
local instance gradedTensorPairFinite (m a n : ℤ) : FiniteDimensional ℚ ((H.tensorGradedFamily J m a).homology n) := by
  obtain ⟨r,hr⟩ := H.bounded_below
  obtain ⟨t,ht⟩ := J.bounded_below
  letI : (H.filtered.weightGraded a).IsStrictlyGE r := H.filtered.weightGraded_isStrictlyGE a r hr
  letI : (J.filtered.weightGraded (m-a)).IsStrictlyGE t := J.filtered.weightGraded_isStrictlyGE (m-a) t ht
  exact CochainTensor.unfilteredTensorCohomology_finite _ _ r t n
    (H.graded_finite_cohomology a) (J.graded_finite_cohomology (m-a))
def tensorGradedSupport (m n : ℤ) : Finset ℤ :=
  Classical.choose (H.filtered.tensor_weightGraded_finite_support J.filtered N M m n)
theorem tensorGradedSupport_spec (m n a : ℤ) (ha : a ∉ H.tensorGradedSupport J N M m n) :
    Subsingleton ((H.tensorGradedFamily J m a).homology n) :=
  (Classical.choose_spec (H.filtered.tensor_weightGraded_finite_support J.filtered N M m n) a ha).2
include N M in
/-- Actual cohomology of the full weight-pair direct sum is finite-dimensional; fixed-degree support is derived. -/
theorem tensorGradedSum_cohomology_finite (m n : ℤ) :
    FiniteDimensional ℚ ((CochainDirectSum.complex (H.tensorGradedFamily J m)).homology n) := by
  classical
  obtain ⟨s,hs⟩ := H.filtered.tensor_weightGraded_finite_support J.filtered N M m n
  let E := (DirectSumFiniteSupport.equiv
    (fun a : ℤ => (H.tensorGradedFamily J m a).homology n) s
    (fun a ha => (hs a ha).2)).trans
      (CochainDirectSum.cohomologyLinearEquiv (H.tensorGradedFamily J m) n)
  exact FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective

/-- Every pair has the required weight m+n, derived from actual HC tensor purity. -/
def tensorGradedPairPure (m a n : ℤ) :
    PureHodgeStructure ((H.tensorGradedFamily J m a).homology n) (m+n) where
  hodge := (((H.weightGradedHodgeComplex a).tensor (J.weightGradedHodgeComplex (m-a)) N M).cohomologyPure n).hodge
  opposed := by
    simpa only [show a+(m-a)+n=m+n by omega] using! (((H.weightGradedHodgeComplex a).tensor (J.weightGradedHodgeComplex (m-a)) N M).cohomologyPure n).opposed
end CodexAIGC.MixedHodge.NormalizedRationalMixedHodgeComplex