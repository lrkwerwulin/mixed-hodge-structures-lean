import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSquareFunctoriality
import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalRelativeBoundary

/-!
# Peters–Steenbrink V, 5.46 and 5.49: naturality of the specified relative LES

A square S : Square i j gives the actual contravariant relative pullback
S.bettiMap : H*(j) -> H*(i). The three equalities below say that this map,
and the ordinary pullbacks along S.right and S.left, commute with all three
specified arrows of the relative cohomology sequence. The connecting map
is the existing cone inclusion followed by the fixed homology shift iso.

These statements apply to every continuous commuting square. No geometric
compactification or MHS hypothesis is required for this cochain naturality.
The projection and connecting-map proofs remain deferred.

-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open CategoryTheory

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.RelativeSquares.Square

variable {U V U' V' : TopCat} {i : U ⟶ V} {j : U' ⟶ V'}

/-- Naturality at the relative-to-ordinary projection:
H^n(j) -> H^n(i) -> H^n(V) equals H^n(j) -> H^n(V') -> H^n(V). -/
theorem relativeToAbsolute_naturality (S : Square i j) (n : ℤ) :
    S.bettiMap n ≫ relativeToAbsolute i n =
      relativeToAbsolute j n ≫ relativeOrdinaryRestriction S.right n := by
  sorry

/-- Naturality at ordinary restriction, obtained by applying actual
homology to the already proved commuting singular-cochain square. -/
theorem relativeOrdinaryRestriction_naturality (S : Square i j) (n : ℤ) :
    relativeOrdinaryRestriction S.right n ≫ relativeOrdinaryRestriction i n =
      relativeOrdinaryRestriction j n ≫ relativeOrdinaryRestriction S.left n := by
  simpa only [relativeOrdinaryRestriction, Functor.map_comp] using
    congrArg
      (fun f => (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) n).map f)
      S.cochain_comm.symm

/-- Naturality at the specified connecting map. The relative pullback on
the right has degree n+1, with the existing cone/shift sign convention. -/
theorem canonicalRelativeBoundary_naturality (S : Square i j) (n : ℤ) :
    relativeOrdinaryRestriction S.left n ≫ canonicalRelativeBoundary i n =
      canonicalRelativeBoundary j n ≫ S.bettiMap (n+1) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05.RelativeSquares.Square
