import CodexAIGCPetersSteenbrinkCh05Sec03GradedKernel
import CodexAIGCPetersSteenbrinkCh05Sec03WeightFunctoriality

/-!
# Peters–Steenbrink Ch. V: verified reduction of Corollary 5.42

This file does NOT claim to prove Theorem 5.41 or canonicality of
Deligne's MHS. Under an actual Hodge-compatible singular pullback and
injection on the genuine weight-k graded quotient, plus the standard
weight-range hypotheses for compact source and target, the stated
kernel formula follows by the existing fully PROVED linear algebra.

Crucially, no existential choice of some non-geometric arbitrary
weight filtration occurs in the conclusion; the same fixed Hodge
structures and their actual pullback are used throughout.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
open CategoryTheory CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- Corollary 5.42: its strictly algebraic deduction from
Theorem 5.41's injectivity, with the actual cohomological map. -/
theorem kernel_formula_from_top_weight_injective
    (f : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.AnalyticAlgebraicMorphism)
    (k : ℕ)
    (H : BettiHodgePullback f k) :
    (letI := H.targetMixed.finite
     letI := H.sourceMixed.finite
     H.targetMixed.mixed.weight.step (k : ℤ) = ⊤ →
     H.sourceMixed.mixed.weight.step ((k : ℤ)-1) = ⊥ →
     Function.Injective (H.mixedMap.gradedLinear (k : ℤ)) →
     LinearMap.ker (CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.absolutePullback f k).hom =
       H.targetMixed.mixed.weight.step ((k : ℤ)-1)) := by
  letI := H.targetMixed.finite
  letI := H.sourceMixed.finite
  intro htop hsource hinj
  have h := kernel_eq_previous_weight_of_graded_injective
    (H.targetMixed.mixed.weight.step (k : ℤ))
    (H.targetMixed.mixed.weight.step ((k : ℤ)-1))
    (H.sourceMixed.mixed.weight.step (k : ℤ))
    (H.sourceMixed.mixed.weight.step ((k : ℤ)-1))
    H.mixedMap.linear htop hsource
    (fun _ hx => H.mixedMap.weight_preserves (k : ℤ) ⟨_,hx,rfl⟩)
    (fun _ hx => H.mixedMap.weight_preserves ((k : ℤ)-1) ⟨_,hx,rfl⟩)
    hinj
  rw [H.underlying] at h
  exact h

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
