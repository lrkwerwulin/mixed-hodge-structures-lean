import CodexAIGCFieldGradedPureGrothendieck
import CodexAIGCCoefficientPureHodgeAdditivity

/-! III-2: the Hodge polynomial of the actual pure weight-graded K0 class
equals the native Hodge-Euler polynomial over every real coefficient field. -/
noncomputable section
universe u
namespace CodexAIGC.MixedHodge
open scoped BigOperators
variable {K : Type*} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]

namespace FieldMixedHodgeStructure
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem graded_hodgeNumber_zero_off_weight (H : FieldMixedHodgeStructure K V)
    (n p q : ℤ) (h : p+q ≠ n) : (H.graded n).hodgeNumber p q = 0 := by
  change Module.finrank ℂ ((H.graded n).realHodge.component (p,q)) = 0
  rw [H.graded_isWeight n (p,q) h]
  simp

end FieldMixedHodgeStructure

namespace FieldMixedHodgeCat

theorem pureGrothendieckClass_hodgePolynomial (X : FieldMixedHodgeCat.{u} K) :
    CoefficientPureGrothendieckGroup.hodgePolynomialHom K (pureGrothendieckClass X) =
      X.hodge.hodgeEulerPolynomial := by
  classical
  obtain ⟨a,b,ha,hb⟩ := X.hodge.weight.bounded
  rw [pureGrothendieckClass_finite_sum X a b ha hb, map_sum]
  simp only [weightGradedClass, CoefficientPureGrothendieckGroup.hodgePolynomialHom_objectClass]
  apply Finsupp.ext
  rintro ⟨p,q⟩
  change (∑ n ∈ Finset.Ioc a b, (X.hodge.graded n).hodgePolynomial : (ℤ × ℤ) →₀ ℤ) (p,q) =
    X.hodge.hodgeEulerPolynomial (p,q)
  simp only [Finsupp.finsetSum_apply]
  change (∑ n ∈ Finset.Ioc a b, (X.hodge.graded n).hodgePolynomial (p,q)) =
    X.hodge.hodgeEulerPolynomial (p,q)
  rw [X.hodge.hodgeEulerPolynomial_apply, Finset.sum_eq_single (p+q)]
  · rw [(X.hodge.graded (p+q)).hodgePolynomial_apply]
    rfl
  · intro n _ hn
    rw [(X.hodge.graded n).hodgePolynomial_apply,
      X.hodge.graded_hodgeNumber_zero_off_weight n p q (Ne.symm hn)]
    simp
  · intro hnot
    rw [(X.hodge.graded (p+q)).hodgePolynomial_apply]
    have hout : p+q ≤ a ∨ b < p+q := by
      simpa only [Finset.mem_Ioc, not_and_or, not_lt, not_le] using hnot
    have hz := X.hodge.hodgeNumber_zero_outside a b p q ha hb hout
    change (X.hodge.hodgeNumber p q : ℤ) = 0
    rw [hz]
    simp

end FieldMixedHodgeCat
end CodexAIGC.MixedHodge
