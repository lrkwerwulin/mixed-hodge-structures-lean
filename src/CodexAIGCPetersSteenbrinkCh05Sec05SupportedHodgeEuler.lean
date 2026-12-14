import CodexAIGCPetersSteenbrinkCh05Sec05CompactSupport

/-!
# Peters–Steenbrink Chapter V, §5.5.2: support for the Hodge Euler class

The existing compactSupportHodgeEuler is a finite sum over a supplied
set of degrees. Here support means that the ACTUAL relative-cohomology
carrier compactSupportBetti C k vanishes outside that set. For a fixed
system of mixed Hodge structures, the sum is independent of the chosen
valid finite support.

These declarations do not assert that arbitrary chosen analytifications
have finite cohomological support, or that arbitrary mixed Hodge
structures are geometrically induced. The supported data below includes
the required evidence and has no unconditional existence theorem.

Validation results are recorded in CodexAIGCPetersSteenbrinkProgress20261119.json.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open scoped BigOperators

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

variable {U : ComplexVariety} {AU : Analytification U}

/-- A finite set supports the actual compactification-pair cohomology
when every carrier outside it is the zero rational vector space. -/
def CompactSupportBettiSupportedIn
    (C : AlgebraicCompactification U AU) (support : Finset ℤ) : Prop :=
  ∀ k : ℤ, k ∉ support → Subsingleton (compactSupportBetti C k)

/-- Existence of a finite support is a property of the actual cohomology;
no such existence is assumed from the name of a compactification. -/
def CompactSupportBettiHasFiniteSupport
    (C : AlgebraicCompactification U AU) : Prop :=
  ∃ support : Finset ℤ, CompactSupportBettiSupportedIn C support

/-- Enlarging a valid cohomological support preserves validity. -/
theorem CompactSupportBettiSupportedIn.mono
    {C : AlgebraicCompactification U AU} {s t : Finset ℤ}
    (hs : CompactSupportBettiSupportedIn C s) (hst : s ⊆ t) :
    CompactSupportBettiSupportedIn C t := by
  intro k hkt
  exact hs k (fun hks => hkt (hst hks))

/-- The signed pure-Hodge Grothendieck class in one cohomological degree. -/
def compactSupportSignedHodgeClass
    {C : AlgebraicCompactification U AU} {k : ℤ}
    (H : MixedStructureOnRelative C.boundaryInclusion k) :
    CoefficientPureGrothendieckGroup ℚ :=
  if Even k then
    FieldMixedHodgeCat.pureGrothendieckClass (compactSupportMixedObject H)
  else
    -(FieldMixedHodgeCat.pureGrothendieckClass (compactSupportMixedObject H))

/-- A zero actual carrier has zero pure-Hodge Grothendieck class.
This uses the existing weight-graded class and its vanishing theorem. -/
theorem compactSupportHodgeClass_eq_zero_of_subsingleton
    {C : AlgebraicCompactification U AU} {k : ℤ}
    (H : MixedStructureOnRelative C.boundaryInclusion k)
    (hzero : Subsingleton (compactSupportBetti C k)) :
    FieldMixedHodgeCat.pureGrothendieckClass
      (compactSupportMixedObject H) = 0 := by
  let X : FieldMixedHodgeCat ℚ := compactSupportMixedObject H
  letI : Subsingleton X.carrier := hzero
  have hclass : ∀ n : ℤ, FieldMixedHodgeCat.weightGradedClass X n = 0 := by
    intro n
    obtain ⟨a, b, ha, hb⟩ := X.hodge.weight.bounded
    have hn : X.hodge.weight.step n = ⊥ := by
      apply (Submodule.eq_bot_iff (X.hodge.weight.step n)).mpr
      intro x _hx
      exact Subsingleton.elim x 0
    exact FieldMixedHodgeCat.weightGradedClass_zero_outside
      X n b n hn hb (Or.inl (le_refl n))
  change (∑ᶠ n, FieldMixedHodgeCat.weightGradedClass X n) = 0
  simp only [hclass, finsum_zero]

/-- The sign does not change the vanishing of a zero carrier's class. -/
theorem compactSupportSignedHodgeClass_eq_zero_of_subsingleton
    {C : AlgebraicCompactification U AU} {k : ℤ}
    (H : MixedStructureOnRelative C.boundaryInclusion k)
    (hzero : Subsingleton (compactSupportBetti C k)) :
    compactSupportSignedHodgeClass H = 0 := by
  have hclass := compactSupportHodgeClass_eq_zero_of_subsingleton H hzero
  simp only [compactSupportSignedHodgeClass, hclass, neg_zero, ite_self]

/-- Terms outside a valid cohomological support vanish for the fixed MHS. -/
theorem compactSupportSignedHodgeClass_eq_zero_outside
    {C : AlgebraicCompactification U AU}
    (H : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k)
    {support : Finset ℤ} (hs : CompactSupportBettiSupportedIn C support)
    (k : ℤ) (hk : k ∉ support) :
    compactSupportSignedHodgeClass (H k) = 0 :=
  compactSupportSignedHodgeClass_eq_zero_of_subsingleton (H k) (hs k hk)

/-- The earlier finite sum is precisely the sum of the signed classes. -/
theorem compactSupportHodgeEuler_eq_sum_signed
    (C : AlgebraicCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k)
    (support : Finset ℤ) :
    compactSupportHodgeEuler C H support =
      ∑ k ∈ support, compactSupportSignedHodgeClass (H k) := rfl

/-- Enlarging a valid support adds only zero terms. The general finite-sum
argument is the existing Finset.sum_subset theorem. -/
theorem compactSupportHodgeEuler_eq_of_support_subset
    (C : AlgebraicCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k)
    {s t : Finset ℤ} (hst : s ⊆ t)
    (hs : CompactSupportBettiSupportedIn C s) :
    compactSupportHodgeEuler C H s = compactSupportHodgeEuler C H t := by
  change (∑ k ∈ s, compactSupportSignedHodgeClass (H k)) =
    ∑ k ∈ t, compactSupportSignedHodgeClass (H k)
  apply Finset.sum_subset hst
  intro k _hkt hks
  exact compactSupportSignedHodgeClass_eq_zero_outside H hs k hks

/-- Two valid finite supports give the same Euler class for the SAME
system of mixed Hodge structures, by comparison with their union. -/
theorem compactSupportHodgeEuler_support_independent
    (C : AlgebraicCompactification U AU)
    (H : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k)
    (s t : Finset ℤ)
    (hs : CompactSupportBettiSupportedIn C s)
    (ht : CompactSupportBettiSupportedIn C t) :
    compactSupportHodgeEuler C H s = compactSupportHodgeEuler C H t := by
  calc
    compactSupportHodgeEuler C H s =
        compactSupportHodgeEuler C H (s ∪ t) :=
      compactSupportHodgeEuler_eq_of_support_subset C H Finset.subset_union_left hs
    _ = compactSupportHodgeEuler C H t :=
      (compactSupportHodgeEuler_eq_of_support_subset C H Finset.subset_union_right ht).symm

/-- A fixed MHS system on the actual compactification-pair cohomology,
together with a finite support and its vanishing evidence. -/
structure SupportedCompactSupportHodgeData
    (C : AlgebraicCompactification U AU) where
  mixed : ∀ k : ℤ, MixedStructureOnRelative C.boundaryInclusion k
  support : Finset ℤ
  supported : CompactSupportBettiSupportedIn C support

namespace SupportedCompactSupportHodgeData

/-- The Euler class of supported actual cohomology data. -/
def euler {C : AlgebraicCompactification U AU}
    (D : SupportedCompactSupportHodgeData C) :
    CoefficientPureGrothendieckGroup ℚ :=
  compactSupportHodgeEuler C D.mixed D.support

/-- The data carries actual evidence that the cohomology has finite support. -/
theorem hasFiniteSupport {C : AlgebraicCompactification U AU}
    (D : SupportedCompactSupportHodgeData C) :
    CompactSupportBettiHasFiniteSupport C :=
  ⟨D.support, D.supported⟩

/-- Computing with any other valid support leaves the Euler class unchanged. -/
theorem euler_eq_on_support {C : AlgebraicCompactification U AU}
    (D : SupportedCompactSupportHodgeData C)
    (support : Finset ℤ) (hs : CompactSupportBettiSupportedIn C support) :
    D.euler = compactSupportHodgeEuler C D.mixed support :=
  compactSupportHodgeEuler_support_independent
    C D.mixed D.support support D.supported hs

end SupportedCompactSupportHodgeData
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
