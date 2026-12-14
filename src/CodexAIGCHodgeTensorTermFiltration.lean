import CodexAIGCHodgeTensorCohomologyTerms
import CodexAIGCCochainTensorFiniteClasses
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace CodexAIGC.MixedHodge.RationalHodgeComplex
open CategoryTheory Complexification
open scoped TensorProduct DirectSum
variable {k l : ℤ} (H : RationalHodgeComplex.{0} k) (J : RationalHodgeComplex.{0} l)
variable (N M : ℤ) [H.filtered.complex.IsStrictlyGE N] [J.filtered.complex.IsStrictlyGE M]
local instance termF_H_GE : (CochainTensor.triviallyBifiltered H.filtered.complex).complex.IsStrictlyGE N := inferInstanceAs (H.filtered.complex.IsStrictlyGE N)
local instance termF_J_GE : (CochainTensor.triviallyBifiltered J.filtered.complex).complex.IsStrictlyGE M := inferInstanceAs (J.filtered.complex.IsStrictlyGE M)
local instance termF_H_zeroGE : (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex.IsStrictlyGE N := CochainTensor.cohomologyZero_boundedBelow _ N
local instance termF_J_zeroGE : (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex.IsStrictlyGE M := CochainTensor.cohomologyZero_boundedBelow _ M
attribute [local instance] tensorCohomologyTerm_finite
/-- The derived pure structure has exactly the finite sum of factor Hodge images along actual tensor inclusions. -/
theorem tensorCohomologyTermPure_hodge_finite (n p : ℤ) :
    (H.tensorCohomologyTermPure J N M n).hodge.step p =
      ⨆ i : CochainTensor.FiniteDegreeIndex N M n,
        (((H.cohomologyPure i.val).tensor (J.cohomologyPure (n-i.val))).hodge.step p).map
          ((CochainTensor.inclusion
            (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
            (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex n i.val).hom.baseChange ℂ) := by
  let A := (CochainTensor.triviallyBifiltered H.filtered.complex).cohomologyZeroComplex
  let B := (CochainTensor.triviallyBifiltered J.filtered.complex).cohomologyZeroComplex
  let e := CochainTensor.finiteTermEquiv A B N M n
  change ((H.finiteTensorCohomologyPure J N M n).hodge.step p).comap
    (e.symm.baseChange ℚ ℂ _ _).toLinearMap = _
  rw [Submodule.comap_equiv_eq_map_symm]
  change ((H.finiteTensorCohomologyPure J N M n).hodge.step p).map
    (e.baseChange ℚ ℂ _ _).toLinearMap = _
  rw [finiteTensorCohomologyPure_hodge_step,Submodule.map_iSup]
  congr 1
  funext i
  rw [← Submodule.map_comp]
  have hc := CochainTensor.finiteTermEquiv_comp_lof A B N M n i
  have hb := congrArg (fun f => f.baseChange ℂ) hc
  simpa only [LinearMap.baseChange_comp] using! congrArg
    (fun f => (((H.cohomologyPure i.val).tensor (J.cohomologyPure (n-i.val))).hodge.step p).map f) hb
end CodexAIGC.MixedHodge.RationalHodgeComplex