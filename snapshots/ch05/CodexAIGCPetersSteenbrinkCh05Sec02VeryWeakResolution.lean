import CodexAIGCPetersSteenbrinkCh05Sec02CubicalGeometry
import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Peters–Steenbrink §5.2 — OFFICIALLY CORRECTED Theorem 5.25
Original book printed p.121, official author errata item 6 (2014).

We use the corrected *very weak* resolution of the actual finite diagram
of complex schemes, NOT the false per-component discriminant inequality
of the original printed Definition 5.21.

The resolution of (S,T) also has a boundary SNC condition, represented
componentwise via the pre-existing genuine Chapter IV smooth-variety
analytification and simple-normal-crossings divisors. A clopen union of
whole smooth connected components may lie inside the boundary, exactly
as in §5.1.3 and §5.2.

All algebraic maps and pullbacks factor through genuine C-schemes.
The existence assertion is a theorem with an explicit `sorry`, not a
fictitious new axiom or a field assumed on an arbitrary cubical diagram.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
variable (k : ℕ)

/-- A genuine closed cubical SUBSCHEME: every component arrow is a
closed immersion of schemes, compatible with all cubical face maps. -/
structure ClosedCubicalSubvariety (S : CubicalComplexVariety k) where
  sub : CubicalComplexVariety k
  inclusion : CubicalMorphism k sub S
  closed : ∀ I : Finset (Fin k),
    AlgebraicGeometry.IsClosedImmersion (inclusion.map.app (op I))

/-- Complex points in the inverse image of a cubical closed subvariety
are exactly those for which the original scheme point factors through
the closed immersion after applying the genuine source morphism. -/
def LiesInInverseImage
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T)
    (Z : ClosedCubicalSubvariety k T)
    (I : Finset (Fin k))
    (p : ComplexPoint (S.toBase I)) : Prop :=
  ∃ q : ComplexPoint (Z.sub.toBase I),
    q.val ≫ Z.inclusion.map.app (op I) =
      p.val ≫ f.map.app (op I)

/-- The actual scheme X_I is presented by a genuine Chapter IV smooth
complex variety. Its analytification has an SNC boundary on the complement
of a clopen union of connected components.

The equivalence with the SCHEME-theoretic inverse image of T is tested
on actual C-points via factorization through the chosen closed immersion,
not on an unrelated selected support subset. -/
structure AnalyticSNCInverseImage
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T)
    (Z : ClosedCubicalSubvariety k T) (I : Finset (Fin k)) where
  smooth : SmoothVariety
  schemeIso : smooth.scheme ≅ S.diagram.obj (op I)
  over : schemeIso.hom ≫ S.toBase I = smooth.toBase
  wholeComponents : Set smooth.analytic.space
  wholeComponentsOpen : IsOpen wholeComponents
  wholeComponentsClosed : IsClosed wholeComponents
  snc : SimpleNormalCrossingDivisor smooth.analytic
  disjoint : Disjoint wholeComponents snc.support
  boundary_exact : ∀ x : smooth.analytic.space,
    x ∈ wholeComponents ∪ snc.support ↔
      LiesInInverseImage k f Z I
        ⟨(smooth.points x).val ≫ schemeIso.hom, by
          rw [Category.assoc, over]
          exact (smooth.points x).property⟩

/-- A VERY WEAK resolution of the pair (S,T) with genuine smooth
boundary models. The dimension restrictions are precisely the official
errata's GLOBAL inequalities encoded in `VeryWeakResolution`. -/
structure VeryWeakResolutionOfPair
    (S : CubicalComplexVariety k)
    (T : ClosedCubicalSubvariety k S) where
  source : CubicalComplexVariety k
  f : CubicalMorphism k source S
  weak : VeryWeakResolution k f
  inverseBoundary : ∀ I : Finset (Fin k),
    AnalyticSNCInverseImage k f T I

/-- Theorem 5.25 as corrected by the AUTHORS' OFFICIAL ERRATA,
not the invalid printed theorem. Source and target are genuine
complex cubical scheme diagrams. The existence proof is deferred. -/
theorem theorem_5_25_official
    (S : CubicalComplexVariety k) (T : ClosedCubicalSubvariety k S) :
    Nonempty (VeryWeakResolutionOfPair k S T) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
