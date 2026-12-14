import CodexAIGCPetersSteenbrinkCh05Sec03SingularCohomology
import CodexAIGCFieldMixedHodgeNumbers

/-!
# Peters–Steenbrink V.3.3: Theorems 5.39, 5.40, weight ranges

Every Hodge number is the *actual* finrank of
Gr_F^p Gr_W^(p+q) H^k(X,C) from the real mixed Hodge
structure on the original Betti cohomology of the variety.
No independent array of numerical "Hodge numbers" is introduced.

Theorem 5.39 asserts that a geometrically constructed MHS exists with the
correct bounds on p,q. It does NOT assert these bounds for every
arbitrary mixed structure on the Betti group. Existence per statement
is an intermediate interface; uniqueness and a SINGLE Deligne MHS
realizing all bounds simultaneously require the canonical filtered
hyperresolution comparison. Definition 5.40
weight-occurrence predicate uses an actual nonzero graded weight.
The weight ranges of Table 5.1 are stated separately.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- The true mixed Hodge number h^{p,q} of the actual H^k(X;Q). -/
def bettiHodgeNumber {X : ComplexVariety} {A : Analytification X}
    {k : ℤ} (H : MixedStructureOnBetti X A k) (p q : ℤ) : ℕ := by
  letI := H.finite
  exact H.mixed.hodgeNumber p q

/-- Definition 5.40: weight m occurs iff the actual Gr_m^W
of H^k(X;Q) is nonzero (not just a remembered integer label). -/
def WeightOccurs {X : ComplexVariety} {A : Analytification X}
    {k : ℤ} (H : MixedStructureOnBetti X A k) (m : ℤ) : Prop := by
  letI := H.finite
  exact ¬Subsingleton (H.mixed.weight.Graded m)

/-- Theorem 5.39(i): 0 ≤ p,q ≤ k for every nonzero mixed Hodge number. -/
theorem theorem_5_39_i {X : ComplexVariety} {A : Analytification X}
    (k : ℕ) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
        0 ≤ p ∧ p ≤ (k : ℤ) ∧ 0 ≤ q ∧ q ≤ (k : ℤ) := by
  sorry

/-- Theorem 5.39(ii): for k>dim X=n, both Hodge indices lie
in [k-n,n]. The dimension is the REAL scheme Krull dimension. -/
theorem theorem_5_39_ii {X : ComplexVariety} {A : Analytification X}
    (n k : ℕ) (hdim : X.dimension = (n : WithBot ℕ∞))
    (hkn : n < k) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
        (k : ℤ) - n ≤ p ∧ p ≤ n ∧
        (k : ℤ) - n ≤ q ∧ q ≤ n := by
  sorry

/-- Theorem 5.39(iii): smoothness implies p+q≥k. -/
theorem theorem_5_39_iii {X : ComplexVariety} {A : Analytification X}
    (k : ℕ) [AlgebraicGeometry.Smooth X.toBase] :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
        (k : ℤ) ≤ p+q := by
  sorry

/-- Theorem 5.39(iv): compactness implies p+q≤k. -/
theorem theorem_5_39_iv {X : ComplexVariety} {A : Analytification X}
    (k : ℕ) [CompactSpace A.space] :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ p q : ℤ, bettiHodgeNumber H p q ≠ 0 →
        p+q ≤ (k : ℤ) := by
  sorry

/-- Table 5.1, general case k≤n: only weights in [0,2k]. -/
theorem weights_general_low {X : ComplexVariety} {A : Analytification X}
    (k n : ℕ) (hkn : k ≤ n) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ m : ℤ, WeightOccurs H m →
        0 ≤ m ∧ m ≤ 2*(k : ℤ) := by
  sorry

/-- Table 5.1, general case k≥n: [2k-2n,2n]. -/
theorem weights_general_high {X : ComplexVariety} {A : Analytification X}
    (k n : ℕ) (hdim : X.dimension = (n : WithBot ℕ∞))
    (hnk : n ≤ k) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ m : ℤ, WeightOccurs H m →
        2*(k : ℤ)-2*n ≤ m ∧ m ≤ 2*(n : ℤ) := by
  sorry

/-- Table 5.1, smooth case: [k,min(2k,2n)]. -/
theorem weights_smooth {X : ComplexVariety} {A : Analytification X}
    (k n : ℕ) [AlgebraicGeometry.Smooth X.toBase]
    (hdim : X.dimension = (n : WithBot ℕ∞)) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ m : ℤ, WeightOccurs H m →
        (k : ℤ) ≤ m ∧ m ≤ min (2*(k : ℤ)) (2*(n : ℤ)) := by
  sorry

/-- Table 5.1, compact case: [max(0,2k-2n),k]. -/
theorem weights_compact {X : ComplexVariety} {A : Analytification X}
    (k n : ℕ) [CompactSpace A.space]
    (hdim : X.dimension = (n : WithBot ℕ∞)) :
    ∃ H : MixedStructureOnBetti X A k,
      ∀ m : ℤ, WeightOccurs H m →
        max 0 (2*(k : ℤ)-2*n) ≤ m ∧ m ≤ (k : ℤ) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
