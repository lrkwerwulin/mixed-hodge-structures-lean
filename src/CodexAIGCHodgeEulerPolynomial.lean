import CodexAIGCHodgeNumbers
import CodexAIGCDeligneDecomposition
import Mathlib.Algebra.DirectSum.LinearMap

/-! The mixed Hodge Euler polynomial from actual graded Hodge dimensions. -/
noncomputable section

namespace CodexAIGC.MixedHodge.MixedHodgeStructure

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Hodge numbers equal dimensions of the proved Deligne components. -/
theorem hodgeNumber_eq_deligne_finrank (H : MixedHodgeStructure V) (p q : ℤ) :
    H.hodgeNumber p q = Module.finrank ℂ (H.deligneComponent p q) :=
  (H.deligneProjectionEquiv p q).finrank_eq.symm

/-- The actual mixed Hodge decomposition has finitely many nonzero components. -/
theorem deligne_finite_support (H : MixedHodgeStructure V) :
    {i : ℤ × ℤ | H.deligneComponent i.1 i.2 ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep H.deligneComponents_independent

/-- Actual Hodge numbers as a bivariate Laurent polynomial with integer coefficients. -/
def hodgeEulerPolynomial (H : MixedHodgeStructure V) : AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  ∑ i ∈ H.deligne_finite_support.toFinset,
    AddMonoidAlgebra.single i (H.hodgeNumber i.1 i.2 : ℤ)

/-- Each coefficient is the corresponding Hodge number, rather than independent numeric data. -/
theorem hodgeEulerPolynomial_apply (H : MixedHodgeStructure V) (p q : ℤ) :
    H.hodgeEulerPolynomial (p, q) = (H.hodgeNumber p q : ℤ) := by
  classical
  unfold hodgeEulerPolynomial
  change (∑ i ∈ H.deligne_finite_support.toFinset,
    Finsupp.single i (H.hodgeNumber i.1 i.2 : ℤ)) (p, q) = (H.hodgeNumber p q : ℤ)
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (p, q)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hnot
    have hs : H.deligneComponent p q = ⊥ := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hnot
    have hz : H.hodgeNumber p q = 0 := by
      rw [H.hodgeNumber_eq_deligne_finrank]
      exact (LinearEquiv.ofEq _ _ hs).finrank_eq.trans (by simp)
    simp [hz]

end CodexAIGC.MixedHodge.MixedHodgeStructure
