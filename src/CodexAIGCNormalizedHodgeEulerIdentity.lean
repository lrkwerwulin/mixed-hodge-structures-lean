import CodexAIGCNormalizedEulerEOneCancellation
import CodexAIGCNormalizedEulerE2Summation
import CodexAIGCNormalizedEulerFiniteSupport
import CodexAIGCRationalSplitPureCategory
import CodexAIGCNormalizedEulerGradedComplex
import CodexAIGCNormalizedEulerInvariance

/-! Book (III-11), normalized rational identity-comparison specialization with
explicit finite E1 and cohomological supports.  No infinite Euler sum is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace CodexAIGC.MixedHodge
open CategoryTheory
namespace NormalizedRationalMixedHodgeComplex
variable (H : NormalizedRationalMixedHodgeComplex.{u})

/-- The actual Hodge-Grothendieck Euler identity, with both finite supports explicit. -/
theorem hodgeGrothendieckEuler_identity (S : H.FiniteEOneSupport)
    (T : H.FiniteCohomologySupport) : H.eOneEulerClass S = H.cohomologyEulerClass T := by
  rw [H.eOneEulerClass_eq_eTwo_sum S,H.cohomologyEulerClass_eq_eTwo_sum S T]

/-- A single finite E1 support suffices: finite total support was derived, not assumed. -/
theorem hodgeGrothendieckEuler_identity_of_finite_eOne (S : H.FiniteEOneSupport) :
    H.eOneEulerClass S = H.cohomologyEulerClass (S.toCohomologySupport H) :=
  H.hodgeGrothendieckEuler_identity S (S.toCohomologySupport H)

/-- Source (III-1) equals (III-11): the summands are actual H^n(GrW_a C),
and the right side uses actual total-cohomology mixed Hodge structures. -/
theorem gradedComplexEuler_eq_cohomologyEuler (S : H.FiniteEOneSupport) :
    H.gradedComplexEulerClass S = H.cohomologyEulerClass (S.toCohomologySupport H) := by
  rw [← H.eOneEulerClass_eq_gradedComplexEuler S]
  exact H.hodgeGrothendieckEuler_identity_of_finite_eOne S

/-- The same genuine identity in the K0 of finite rational-split pure Hodge structures.
This uses the proved exact-category K0 equivalence, with no real-weight descent claim. -/
theorem rationalSplitPureEuler_identity (S : H.FiniteEOneSupport)
    (T : H.FiniteCohomologySupport) :
    mixedRationalSplitPureK0Equiv (H.eOneEulerClass S) =
      mixedRationalSplitPureK0Equiv (H.cohomologyEulerClass T) :=
  congrArg mixedRationalSplitPureK0Equiv (H.hodgeGrothendieckEuler_identity S T)

/-- The graded-complex Euler class respects actual filtered quasi-isomorphisms. -/
theorem gradedComplexEulerClass_invariant {J : NormalizedRationalMixedHodgeComplex.{u}}
    (f : H ⟶ J) (hf : ∀ n, Function.Bijective (f.cohomologyLinear n))
    (S : H.FiniteEOneSupport) (T : J.FiniteEOneSupport) :
    H.gradedComplexEulerClass S = J.gradedComplexEulerClass T := by
  rw [H.gradedComplexEuler_eq_cohomologyEuler S,J.gradedComplexEuler_eq_cohomologyEuler T]
  exact cohomologyEulerClass_invariant f hf _ _

/-- Applying the actual Hodge-polynomial invariant to the genuine K0 Euler identity. -/
theorem hodgePolynomialEuler_identity (S : H.FiniteEOneSupport)
    (T : H.FiniteCohomologySupport) :
    (∑ i ∈ S.indices, eulerSign i.2 •
      ((H.eOnePure i.1 i.2).toMixed).hodgeEulerPolynomial) =
    ∑ n ∈ T.degrees, eulerSign n • (H.cohomologyMixed n).hodgeEulerPolynomial := by
  have he := congrArg MixedGrothendieckGroup.hodgePolynomialHom
    (H.hodgeGrothendieckEuler_identity S T)
  rwa [H.eOneEulerClass_hodgePolynomial S,H.cohomologyEulerClass_hodgePolynomial T] at he

end NormalizedRationalMixedHodgeComplex
end CodexAIGC.MixedHodge

