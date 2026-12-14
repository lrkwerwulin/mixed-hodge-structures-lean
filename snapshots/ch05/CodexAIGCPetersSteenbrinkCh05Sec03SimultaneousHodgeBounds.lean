import CodexAIGCPetersSteenbrinkCh05Sec03EuclideanAnalytification
import CodexAIGCPetersSteenbrinkCh05Sec03HodgeBounds
import CodexAIGCPetersSteenbrinkCh05Sec03WeightPurityDefinition

/-!
# Theorem 5.39, Definition 5.40 and Table 5.1: simultaneous hypotheses

The old eight existence statements choose potentially DIFFERENT mixed
Hodge structures. This file records all restrictions on ONE fixed H
in each degree, for finite-type geometry with certified Euclidean topology.
It does not call a choice satisfying numerical bounds the Deligne MHS:
comparison with the logarithmic hyperresolution is a separate obligation.

This supplies a coherent statement target and allows the elementary
smooth-compact purity deduction without changing filtrations mid-proof.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- All four parts of Theorem 5.39 on the SAME actual Betti MHS. -/
structure SimultaneousHodgeNumberBounds {X : ComplexVariety}
    {A : Analytification X} {k : ℕ}
    (H : MixedStructureOnBetti X A k) : Prop where
  general : ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
    0 ≤ p ∧ p ≤ (k : ℤ) ∧ 0 ≤ q ∧ q ≤ (k : ℤ)
  highDegree : ∀ n : ℕ, X.dimension = (n : WithBot ℕ∞) → n < k →
    ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
      (k : ℤ)-n ≤ p ∧ p ≤ n ∧ (k : ℤ)-n ≤ q ∧ q ≤ n
  smooth : AlgebraicGeometry.Smooth X.toBase →
    ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 → (k : ℤ) ≤ p+q
  compact : CompactSpace A.space →
    ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 → p+q ≤ (k : ℤ)

/-- Every row of Table 5.1 for the SAME weight filtration.
The dimension and smoothness are scheme-theoretic, and compactness
refers to the certified analytic topology when used below. -/
structure SimultaneousWeightBounds {X : ComplexVariety}
    {A : Analytification X} {k : ℕ}
    (H : MixedStructureOnBetti X A k) : Prop where
  general : ∀ m : ℤ, WeightOccurs H m → 0 ≤ m ∧ m ≤ 2*(k : ℤ)
  highDegree : ∀ n : ℕ, X.dimension = (n : WithBot ℕ∞) → n ≤ k →
    ∀ m : ℤ, WeightOccurs H m → 2*(k : ℤ)-2*n ≤ m ∧ m ≤ 2*(n : ℤ)
  smoothLower : AlgebraicGeometry.Smooth X.toBase →
    ∀ m : ℤ, WeightOccurs H m → (k : ℤ) ≤ m
  smoothUpper : AlgebraicGeometry.Smooth X.toBase →
    ∀ n : ℕ, X.dimension = (n : WithBot ℕ∞) →
      ∀ m : ℤ, WeightOccurs H m → m ≤ min (2*(k : ℤ)) (2*(n : ℤ))
  compactUpper : CompactSpace A.space →
    ∀ m : ℤ, WeightOccurs H m → m ≤ (k : ℤ)
  compactLower : CompactSpace A.space →
    ∀ n : ℕ, X.dimension = (n : WithBot ℕ∞) →
      ∀ m : ℤ, WeightOccurs H m → max 0 (2*(k : ℤ)-2*n) ≤ m

/-- Coherent numerical portion of Theorems 5.33 and 5.39: one family
of MHS on the actual Betti groups, with ALL restrictions simultaneously.
This is stronger than separately existential bounds but does not yet
specify geometric canonicality, functoriality or uniqueness. -/
theorem theorem_5_39_simultaneous_euclidean {X : ComplexVariety}
    (A : EuclideanAnalytification X) :
    ∃ H : ∀ k : ℕ, MixedStructureOnBetti X A.analytic k,
      ∀ k : ℕ, SimultaneousHodgeNumberBounds (H k) ∧
        SimultaneousWeightBounds (H k) := by
  sorry

/-- For a fixed H satisfying the simultaneous bounds, smoothness and
compactness force weight k. No second Hodge structure is introduced. -/
theorem SimultaneousWeightBounds.pure_of_smooth_compact
    {X : ComplexVariety} {A : Analytification X} {k : ℕ}
    {H : MixedStructureOnBetti X A k}
    (bounds : SimultaneousWeightBounds H)
    (hs : AlgebraicGeometry.Smooth X.toBase) (hc : CompactSpace A.space) :
    BettiPureOfWeight H (k : ℤ) := by
  intro m hm
  exact le_antisymm (bounds.compactUpper hc m hm) (bounds.smoothLower hs m hm)

/-- Hodge indices for the same smooth compact H lie on p+q=k. -/
theorem SimultaneousHodgeNumberBounds.diagonal_of_smooth_compact
    {X : ComplexVariety} {A : Analytification X} {k : ℕ}
    {H : MixedStructureOnBetti X A k}
    (bounds : SimultaneousHodgeNumberBounds H)
    (hs : AlgebraicGeometry.Smooth X.toBase) (hc : CompactSpace A.space)
    (p q : ℤ) (hpq : bettiHodgeNumber H p q ≠ 0) :
    p+q = (k : ℤ) :=
  le_antisymm (bounds.compact hc p q hpq) (bounds.smooth hs p q hpq)

/-- Explicit finite cohomological support for the Hodge Euler sums:
cohomology vanishes above twice the actual complex dimension. -/
theorem euclidean_betti_vanish_above_dimension {X : ComplexVariety}
    (A : EuclideanAnalytification X) (n k : ℕ)
    (hdim : X.dimension = (n : WithBot ℕ∞)) (hk : 2*n < k) :
    Subsingleton (Betti X A.analytic k) := by
  sorry

/-- Ordinary derived cohomology of the degree-zero constant sheaf
vanishes in negative degrees. Kept as an explicit statement target. -/
theorem euclidean_betti_vanish_negative {X : ComplexVariety}
    (A : EuclideanAnalytification X) (k : ℤ) (hk : k < 0) :
    Subsingleton (Betti X A.analytic k) := by
  sorry

/-- A finite support exists also for the empty variety, where Krull
dimension is bottom and a chosen natural-number dimension is unsuitable. -/
theorem euclidean_betti_finite_support {X : ComplexVariety}
    (A : EuclideanAnalytification X) :
    ∃ N : ℕ, ∀ k : ℤ, k < 0 ∨ (N : ℤ) < k →
      Subsingleton (Betti X A.analytic k) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
