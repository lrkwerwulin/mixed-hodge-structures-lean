import CodexAIGCIntegerCochainAcyclic
import CodexAIGCIntegerSingleTensor
noncomputable section
namespace CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
open CategoryTheory HomologicalComplex

/-- The actual total tensor cohomology, transported through a genuine chain isomorphism. -/
def integerTotalTensorHZeroEquiv : integerTotalTensor.homology 0 ≃ₗ[ℤ] InfiniteTwoTorsion :=
  (((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℤ) 0).mapIso
    integerRawTensorTotalIso).symm.toLinearEquiv).trans integerRawTensorHZeroEquiv

theorem integerTotalTensorHZero_not_finite :
    ¬ Module.Finite ℤ (integerTotalTensor.homology 0) := by
  intro h
  letI := h
  exact infiniteTwoTorsion_not_finite (Module.Finite.equiv integerTotalTensorHZeroEquiv)

/-- A diagnostic of raw, non-free representatives only. The book's free-cochain
convention and the complete coefficient MHC comparison data are separate obligations. -/
theorem actualIntegerRawTensorDiagnostic :
    (∀ n, integerSumCochain.ExactAt n) ∧
      ¬ Module.Finite ℤ (integerTotalTensor.homology 0) :=
  ⟨integerSumCochain_exact, integerTotalTensorHZero_not_finite⟩
end CodexAIGC.MixedHodge.RawIntegerTensorDiagnostic
