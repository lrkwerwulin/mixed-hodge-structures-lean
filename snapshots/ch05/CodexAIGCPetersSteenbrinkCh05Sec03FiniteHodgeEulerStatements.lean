import CodexAIGCPetersSteenbrinkCh05Sec03SimultaneousHodgeBounds
import CodexAIGCPetersSteenbrinkCh05Sec03HodgeCharacter
import CodexAIGCPetersSteenbrinkCh05Sec05EuclideanCompactifications

/-!
# Theorem 5.33(ii), (V-14) and (V-18): finite support and well-defined sums

The raw Euler-sum functions accept any Finset of degrees. The interfaces
below require actual cohomological vanishing outside that support; zero
terms may then be added or removed without changing the result.

Hodge structures are fixed throughout each comparison. No claim is made
that arbitrary choices of MHS on the same vector spaces give the same
Hodge character. Independence of hyperresolution/compactification and
the strata formula remain separate, genuinely geometric obligations.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory CategoryTheory.Limits
open CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- A finite-degree MHS family with ACTUAL support on the Euclidean
Betti cohomology. This is data, not a declaration of its canonicality. -/
structure EuclideanHodgeEulerData (X : ComplexVariety)
    (A : EuclideanAnalytification X) where
  mixed : ∀ k : ℤ, MixedStructureOnBetti X A.analytic k
  support : Finset ℤ
  supported : SupportsCohomology X A.analytic support

/-- (V-14), now with the support certificate required by the interface. -/
def EuclideanHodgeEulerData.character {X : ComplexVariety}
    {A : EuclideanAnalytification X} (H : EuclideanHodgeEulerData X A) :
    CoefficientPureGrothendieckGroup ℚ :=
  hodgeGrothendieckEuler X A.analytic H.mixed H.support

/-- (V-15), the corresponding finitely supported Hodge polynomial. -/
def EuclideanHodgeEulerData.polynomial {X : ComplexVariety}
    {A : EuclideanAnalytification X} (H : EuclideanHodgeEulerData X A) :
    AddMonoidAlgebra ℤ (ℤ × ℤ) :=
  hodgeEulerPolynomial X A.analytic H.mixed H.support

/-- Support independence for the SAME fixed family of Hodge structures.
The support hypotheses cannot be omitted from this statement. -/
theorem hodgeGrothendieckEuler_support_independent
    {X : ComplexVariety} {A : Analytification X}
    (H : ∀ k : ℤ, MixedStructureOnBetti X A k)
    (s t : Finset ℤ) (hs : SupportsCohomology X A s)
    (ht : SupportsCohomology X A t) :
    hodgeGrothendieckEuler X A H s = hodgeGrothendieckEuler X A H t := by
  sorry

/-- The polynomial has the same finite-support independence. -/
theorem hodgeEulerPolynomial_support_independent
    {X : ComplexVariety} {A : Analytification X}
    (H : ∀ k : ℤ, MixedStructureOnBetti X A k)
    (s t : Finset ℤ) (hs : SupportsCohomology X A s)
    (ht : SupportsCohomology X A t) :
    hodgeEulerPolynomial X A H s = hodgeEulerPolynomial X A H t := by
  sorry

/-- A finite supporting degree set exists for certified finite-type geometry.
Its proof is the topological finite-cohomological-support theorem. -/
theorem euclidean_supportsCohomology_exists {X : ComplexVariety}
    (A : EuclideanAnalytification X) :
    ∃ s : Finset ℤ, SupportsCohomology X A.analytic s := by
  sorry

/-- The comparison changes only the finite support, not the MHS family. -/
theorem EuclideanHodgeEulerData.character_eq_of_same_mixed
    {X : ComplexVariety} {A : EuclideanAnalytification X}
    (H K : EuclideanHodgeEulerData X A) (h : H.mixed = K.mixed) :
    H.character = K.character := by
  unfold character
  rw [h]
  exact hodgeGrothendieckEuler_support_independent K.mixed
    H.support K.support H.supported K.supported

/-- Compact-support version of the actual finite-support condition. -/
def SupportsCompactBetti {U : ComplexVariety}
    {AU : EuclideanAnalytification U}
    (C : EuclideanCompactification U AU) (s : Finset ℤ) : Prop :=
  ∀ k : ℤ, k ∉ s → IsZero (C.compactBetti k)

/-- (V-18) input: fixed relative MHS on the true compactification cone,
with a finite support certified on the actual underlying cohomology. -/
structure EuclideanCompactHodgeEulerData
    {U : ComplexVariety} {AU : EuclideanAnalytification U}
    (C : EuclideanCompactification U AU) where
  mixed : ∀ k : ℤ, MixedStructureOnRelative C.toAlgebraic.boundaryInclusion k
  support : Finset ℤ
  supported : SupportsCompactBetti C support

/-- The compact-support Hodge character of the certified family. -/
def EuclideanCompactHodgeEulerData.character
    {U : ComplexVariety} {AU : EuclideanAnalytification U}
    {C : EuclideanCompactification U AU} (H : EuclideanCompactHodgeEulerData C) :
    CoefficientPureGrothendieckGroup ℚ :=
  compactSupportHodgeEuler C.toAlgebraic H.mixed H.support

/-- Compact-support finite-sum independence, without changing the
compactification or the selected geometric Hodge structures. -/
theorem compactSupportHodgeEuler_support_independent
    {U : ComplexVariety} {AU : EuclideanAnalytification U}
    (C : EuclideanCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.toAlgebraic.boundaryInclusion k)
    (s t : Finset ℤ) (hs : SupportsCompactBetti C s)
    (ht : SupportsCompactBetti C t) :
    compactSupportHodgeEuler C.toAlgebraic H s =
      compactSupportHodgeEuler C.toAlgebraic H t := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
