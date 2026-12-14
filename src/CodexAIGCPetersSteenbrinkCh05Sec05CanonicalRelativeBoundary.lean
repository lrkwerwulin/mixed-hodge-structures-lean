import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Peters–Steenbrink V, Proposition 5.46: the prescribed connecting map

The connecting map is not a structure field. It is the homology of the
literal inclusion C*(U)→Cone(i*), followed by mathlib's natural shift
isomorphism H^n(Cone(i*)) ≅ H^(n+1)(Cone(i*)[-1]). This fixes its sign
normalization together with the existing relative cone projection.

The long-exact-sequence theorem below is a statement with a deferred
proof. All its arrows, including the boundary, are fully specified
and contain no local sorry. No geometry or MHS hypothesis is required
for this underlying cochain algebra.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- The canonical shift comparison for the actual relative cone. -/
def relativeConeShiftIso {U V : TopCat} (i : U ⟶ V) (n : ℤ) :
    relativeSingularCohomology i (n+1) ≅
      (CochainComplex.mappingCone (singularCochainPullback i)).homology n :=
  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) 0).shiftIso
    (-1) (n+1) n (by omega)).app
      (CochainComplex.mappingCone (singularCochainPullback i))

/-- The prescribed boundary H^n(U)→H^(n+1)(V,U), from cone inclusion. -/
def canonicalRelativeBoundary {U V : TopCat} (i : U ⟶ V) (n : ℤ) :
    (singularCochains U).homology n ⟶ relativeSingularCohomology i (n+1) :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map
    (CochainComplex.mappingCone.inr (singularCochainPullback i)) ≫
      (relativeConeShiftIso i n).inv

/-- Ordinary singular-cohomology restriction, the middle arrow of the LES. -/
def relativeOrdinaryRestriction {U V : TopCat} (i : U ⟶ V) (n : ℤ) :
    (singularCochains V).homology n ⟶ (singularCochains U).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map
    (singularCochainPullback i)

/-- Proposition 5.46, underlying exactness with ALL THREE arrows fixed.
There is no existential choice of a connecting homomorphism. -/
theorem proposition_5_46_canonical_exact
    {U V : TopCat} (i : U ⟶ V) (n : ℤ) :
    Function.Exact (relativeToAbsolute i n).hom
      (relativeOrdinaryRestriction i n).hom ∧
    Function.Exact (relativeOrdinaryRestriction i n).hom
      (canonicalRelativeBoundary i n).hom ∧
    Function.Exact (canonicalRelativeBoundary i n).hom
      (relativeToAbsolute i (n+1)).hom := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
