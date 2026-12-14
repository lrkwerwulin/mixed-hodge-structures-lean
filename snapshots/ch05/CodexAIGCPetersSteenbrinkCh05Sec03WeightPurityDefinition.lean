import CodexAIGCPetersSteenbrinkCh05Sec03HodgeBounds

/-!
# Peters–Steenbrink Chapter V, Definition 5.40 (complete)

The existing WeightOccurs predicate formalizes the first sentence.
This file completes the second sentence: purity of weight m means
that m is the ONLY weight that occurs on the actual graded pieces
of H^k(X;Q). It is not a separate numerical flag or an arbitrary
statement about the Hodge filtration alone.
-/
noncomputable section
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- Definition 5.40 (second sentence): an actual mixed Hodge
structure is pure of weight m iff every nonzero Gr^W_n has n=m. -/
def BettiPureOfWeight {X : ComplexVariety}
    {A : Analytification X} {k : ℤ}
    (H : MixedStructureOnBetti X A k) (m : ℤ) : Prop :=
  ∀ n : ℤ, WeightOccurs H n → n = m

/-- Exact comparison with the formulation using vanishing of all
graded weight pieces away from m. -/
theorem bettiPureOfWeight_iff_grades
    {X : ComplexVariety} {A : Analytification X} {k : ℤ}
    (H : MixedStructureOnBetti X A k) (m : ℤ) :
    BettiPureOfWeight H m ↔
      ∀ n : ℤ, n ≠ m →
        Subsingleton (letI := H.finite; H.mixed.weight.Graded n) := by
  constructor
  · intro h n hn
    by_contra hg
    have hocc : WeightOccurs H n := by
      simpa [WeightOccurs] using hg
    exact hn (h n hocc)
  · intro h n hn
    by_contra hne
    have hsub := h n hne
    exact hn (by simpa [WeightOccurs] using hsub)

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
