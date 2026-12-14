import CodexAIGCPetersSteenbrinkCh05Sec02VeryWeakResolution
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.Irreducible

/-!
# Peters–Steenbrink Chapter V §5.2, Definitions 5.14 and 5.19

The source defines proper modifications and resolutions of ordinary
varieties, plus a minimal discriminant. Here we use the previously
defined actual 0-cubical complex C-schemes (canonically equivalent
to ordinary schemes), morphisms, and minimal scheme-theoretic
discriminant data. The generic-isomorphism condition is a genuine
open restriction, not just a bijection on underlying points.

Theorem 5.16 requires PROJECTIVITY of the resolution morphism.
Mathlib currently has properness and projective-scheme construction
fragments but not the general IsProjective-morphism API required
for the full theorem. The result below is explicitly restricted to
the proper/smooth/SNC portion and is NOT a formalization of the
source's full projectivity conclusion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02

/-- Definition 5.14: a proper modification of actual 0-cubical
C-varieties, an isomorphism on a Zariski-dense open subset.
The discriminant is minimal among such closed subsets. -/
structure ProperModification (S : CubicalComplexVariety 0) where
  source : CubicalComplexVariety 0
  f : CubicalMorphism 0 source S
  proper : f.IsProper 0
  discriminant : CubicalDiscriminant 0 f
  genericallyIso : Dense ((discriminant.closed.locus ∅)ᶜ)

/-- Definition 5.14: a resolution has smooth source. -/
structure ResolutionOfVariety (S : CubicalComplexVariety 0)
    extends ProperModification S where
  sourceSmooth : AlgebraicGeometry.Smooth (source.toBase ∅)

/-- The discriminant of a resolution is a genuine Zariski-closed
subset of the original complex scheme. -/
def ProperModification.discriminantLocus
    {S : CubicalComplexVariety 0} (R : ProperModification S) :
    Set (S.diagram.obj (op ∅)) :=
  R.discriminant.closed.locus ∅

/-- Definition 5.19 in the ordinary 0-cubical case: the chosen
discriminant is actually minimal among all closed cubical loci with
isomorphic open restrictions. -/
theorem ProperModification.discriminant_minimal
    {S : CubicalComplexVariety 0} (R : ProperModification S)
    (E : ClosedCubicalLocus 0 S)
    (hE : ∀ I, IsIso
      ((R.f.map.app (op I)) ∣_ (E.openComplement 0 I))) :
    R.discriminantLocus ⊆ E.locus ∅ :=
  R.discriminant.minimal E hE ∅

/-- Theorem 5.16, proper-SNC component only:
For an irreducible complex variety S and a closed algebraic
subvariety T, there exists a smooth proper modification R
whose inverse image of T is a union of whole components and an
SNC divisor on its smooth source, with actual analytic/algebraic
point compatibility.

The additional conclusion PROJECTIVE f is deliberately not claimed.
-/
theorem theorem_5_16_proper_snc
    (S : CubicalComplexVariety 0)
    (T : ClosedCubicalSubvariety 0 S)
    (irr : IrreducibleSpace (S.diagram.obj (op ∅))) :
    ∃ R : ResolutionOfVariety S,
      Nonempty (AnalyticSNCInverseImage 0 R.f T ∅) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
