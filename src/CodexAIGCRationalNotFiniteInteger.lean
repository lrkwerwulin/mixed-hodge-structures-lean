import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Rat
import Mathlib.Algebra.Ring.Int.Field

/-! The rational numbers are not a finite module over the integers.
Finite algebra extensions are integral, and an integral subring of a field
is a field. Applying this to the actual embedding of integers in rationals
would incorrectly make the integers a field. -/
noncomputable section
namespace CodexAIGC.MixedHodge

theorem rational_not_finite_integer : ¬ Module.Finite ℤ ℚ := by
  intro h
  letI := h
  exact Int.not_isField
    (isField_of_isIntegral_of_isField
      (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

end CodexAIGC.MixedHodge
