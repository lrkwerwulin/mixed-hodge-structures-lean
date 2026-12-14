import CodexAIGCCoefficientHodgeStructure

/-! Coefficients of the actual Hodge-number Laurent polynomial of
Definition 2.1, including finite coefficient modules with torsion. -/
noncomputable section
namespace CodexAIGC.MixedHodge

namespace RealHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem hodgePolynomial_apply (H : RealHodgeStructure V) (p q : ℤ) :
    H.hodgePolynomial (p,q)=(H.hodgeNumber p q : ℤ) := by
  classical
  unfold hodgePolynomial
  change (∑ i ∈ H.finite_support.toFinset,
    Finsupp.single i (H.hodgeNumber i.1 i.2 : ℤ)) (p,q)=(H.hodgeNumber p q : ℤ)
  rw [Finsupp.finsetSum_apply,Finset.sum_eq_single (p,q)]
  · simp
  · intro i _ hi
    simp [hi]
  · intro hnot
    have hs : H.component (p,q)=⊥ := by
      simpa only [Set.Finite.mem_toFinset,Set.mem_setOf_eq,not_not] using hnot
    have hz : H.hodgeNumber p q=0 := by
      unfold hodgeNumber
      exact (LinearEquiv.ofEq _ _ hs).finrank_eq.trans (by simp)
    simp [hz]

end RealHodgeStructure

namespace CoefficientHodgeStructure
variable {R : Type*} [CommRing R] [Algebra R ℝ]
  {V : Type*} [AddCommGroup V] [Module R V] [Module.Finite R V]

theorem hodgePolynomial_apply (H : CoefficientHodgeStructure R V) (p q : ℤ) :
    H.hodgePolynomial (p,q)=(H.hodgeNumber p q : ℤ) :=
  H.realHodge.hodgePolynomial_apply p q

end CoefficientHodgeStructure
end CodexAIGC.MixedHodge
