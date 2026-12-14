import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Peters–Steenbrink §5.3.3, Theorem 5.41 and Corollaries 5.42–5.43

We use actual singular cohomology and the actual pullback induced by
an algebraic morphism together with its analytification. In particular,
the kernel in the corollaries is the kernel of this map, and Gr^W_k is
the actual quotient of the weight filtration (not an abstract label).

The source theorem presupposes the *canonical* Deligne MHS. The
current infrastructure only supplies mixed structures on Betti groups,
not yet their canonicality under compactification/hyperresolution.
The proof obligations below explicitly include compatible choices.
The topology on chosen analytifications also awaits comparison with
the canonical Euclidean topology of complex algebraic varieties.

The corollary's resolution map is represented by an actual proper,
surjective algebraic map with smooth compact source; the birational
property is not required for its kernel equality, as Cor. 5.43
proves the stronger assertion for surjective maps of pure Hodge source.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- A concrete MHS morphism whose underlying map is *exactly*
the pullback on actual singular cohomology of the algebraic map. -/
structure BettiHodgePullback (f : AnalyticAlgebraicMorphism)
    (k : ℤ) where
  targetMixed : AbsoluteMixed f.targetAnalytic.space k
  sourceMixed : AbsoluteMixed f.sourceAnalytic.space k
  mixedMap : letI := targetMixed.finite
    letI := sourceMixed.finite
    FieldMixedHodgeMorphism targetMixed.mixed sourceMixed.mixed
  underlying : letI := targetMixed.finite
    letI := sourceMixed.finite
    mixedMap.linear = (absolutePullback f k).hom

/-- Definition: a selected H^k has pure weight k if all its graded
pieces outside degree k vanish. It refers to the ACTUAL filtration. -/
def AbsolutePureOfWeight (X : TopCat) (k : ℤ)
    (H : AbsoluteMixed X k) : Prop :=
  letI := H.finite
  ∀ m : ℤ, m ≠ k → Subsingleton (H.mixed.weight.Graded m)

/-- Theorem 5.41. A surjective morphism between compact algebraic
varieties induces an injective homomorphism on Gr^W_k of H^k.
The graded arrow comes from the actual singular-cohomology pullback. -/
theorem theorem_5_41
    (f : AnalyticAlgebraicMorphism)
    [CompactSpace f.targetAnalytic.space]
    [CompactSpace f.sourceAnalytic.space]
    (surjective : Function.Surjective f.algebraic)
    (k : ℕ) :
    ∃ H : BettiHodgePullback f k,
      Function.Injective
        (letI := H.targetMixed.finite
         letI := H.sourceMixed.finite
         H.mixedMap.gradedLinear (k : ℤ)) := by
  sorry

/-- Corollary 5.42. A proper surjection from a smooth compact
variety has kernel equal to W_(k-1) on H^k(X). For a resolution,
the hypotheses automatically hold. It is the actual kernel of
the continuous singular-cohomology pullback. -/
theorem corollary_5_42
    (f : AnalyticAlgebraicMorphism)
    [CompactSpace f.targetAnalytic.space]
    [CompactSpace f.sourceAnalytic.space]
    [AlgebraicGeometry.IsProper f.algebraic]
    [AlgebraicGeometry.Smooth f.source.toBase]
    (surjective : Function.Surjective f.algebraic)
    (k : ℕ) :
    ∃ H : BettiHodgePullback f k,
      (letI := H.targetMixed.finite
       LinearMap.ker (absolutePullback f k).hom =
         H.targetMixed.mixed.weight.step ((k : ℤ) - 1)) := by
  sorry

/-- Corollary 5.43. For a proper surjection of compact varieties
with pure weight-k cohomology of the source, the kernel of
H^k(X) → H^k(Y) equals the weight-(k-1) subspace of H^k(X). -/
theorem corollary_5_43
    (f : AnalyticAlgebraicMorphism)
    [CompactSpace f.targetAnalytic.space]
    [CompactSpace f.sourceAnalytic.space]
    (surjective : Function.Surjective f.algebraic)
    (k : ℕ)
    (H : BettiHodgePullback f k)
    (sourcePure : AbsolutePureOfWeight f.sourceAnalytic.space k H.sourceMixed) :
    (letI := H.targetMixed.finite
     LinearMap.ker (absolutePullback f k).hom =
       H.targetMixed.mixed.weight.step ((k : ℤ) - 1)) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
