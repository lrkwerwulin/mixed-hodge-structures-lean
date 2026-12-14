import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSquareFunctoriality
import CodexAIGCPetersSteenbrinkCh05Sec05CanonicalRelativeBoundary
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeTriples

/-!
# Peters–Steenbrink V, Corollary 5.51: fixed arrows for a closed triple

The earlier RelativeTriangleMaps record left the two cochain maps as
inputs subject only to ambient-projection identities. That does not
uniquely specify the canonical relative maps. Here j*, i*, and delta
are concrete definitions from the actual square and cone constructions.

The topological exactness theorem is stated for these specific maps.
The fixed-MHS goal explicitly uses these same arrows; it is NOT asserted
for arbitrary mixed Hodge structures chosen on the cohomology groups.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
namespace AlgebraicClosedTriple

/-- Square of inclusions (X,B)→(X,A). Relative pullback gives j*. -/
def canonicalJSquare (T : AlgebraicClosedTriple) :
    RelativeSquares.Square T.incBX.analytic T.incAX.analytic where
  left := T.incBA.analytic
  right := 𝟙 T.AX.space
  comm := by simpa only [Category.comp_id] using T.analytic_comp

/-- Square of inclusions (A,B)→(X,B). Relative pullback gives i*. -/
def canonicalISquare (T : AlgebraicClosedTriple) :
    RelativeSquares.Square T.incBA.analytic T.incBX.analytic where
  left := 𝟙 T.AB.space
  right := T.incAX.analytic
  comm := by simpa only [Category.id_comp] using T.analytic_comp.symm

/-- The prescribed cochain map C*(X,A)→C*(X,B). -/
def canonicalJComplex (T : AlgebraicClosedTriple) :
    relativeSingularCochainComplex T.incAX.analytic ⟶
      relativeSingularCochainComplex T.incBX.analytic :=
  T.canonicalJSquare.cochainMap

/-- The prescribed cochain map C*(X,B)→C*(A,B). -/
def canonicalIComplex (T : AlgebraicClosedTriple) :
    relativeSingularCochainComplex T.incBX.analytic ⟶
      relativeSingularCochainComplex T.incBA.analytic :=
  T.canonicalISquare.cochainMap

/-- Corollary 5.51's j*: H^n(X,A)→H^n(X,B). -/
def canonicalJStar (T : AlgebraicClosedTriple) (n : ℤ) : T.HXA n ⟶ T.HXB n :=
  T.canonicalJSquare.bettiMap n

/-- Corollary 5.51's i*: H^n(X,B)→H^n(A,B). -/
def canonicalIStar (T : AlgebraicClosedTriple) (n : ℤ) : T.HXB n ⟶ T.HAB n :=
  T.canonicalISquare.bettiMap n

/-- Corollary 5.51's connecting morphism, as
H^n(A,B)→H^n(A)→H^(n+1)(X,A), with the cone/shift normalization. -/
def canonicalTripleBoundary (T : AlgebraicClosedTriple) (n : ℤ) :
    T.HAB n ⟶ T.HXA (n+1) :=
  relativeToAbsolute T.incBA.analytic n ≫
    canonicalRelativeBoundary T.incAX.analytic n

/-- The actual three exactness conditions on the specified triple LES. -/
def CanonicalTripleExact (T : AlgebraicClosedTriple) : Prop :=
  ∀ n : ℤ,
    Function.Exact (T.canonicalJStar n).hom (T.canonicalIStar n).hom ∧
    Function.Exact (T.canonicalIStar n).hom (T.canonicalTripleBoundary n).hom ∧
    Function.Exact (T.canonicalTripleBoundary n).hom (T.canonicalJStar (n+1)).hom

/-- Corollary 5.51, underlying rational LES: no arrows are existentially
chosen. The proof by the cone triangle of a composite is deferred. -/
theorem corollary_5_51_canonical_exact (T : AlgebraicClosedTriple) :
    T.CanonicalTripleExact := by
  sorry

/-- The full MHS compatibility goal for fixed relative structures.
The geometric Deligne models must be supplied before this goal can
be proved; there is no assertion for all arbitrary filtrations. -/
def Corollary551MHSGoal (T : AlgebraicClosedTriple)
    (XA : ∀ n : ℤ, MixedStructureOnRelative T.incAX n)
    (XB : ∀ n : ℤ, MixedStructureOnRelative T.incBX n)
    (AB : ∀ n : ℤ, MixedStructureOnRelative T.incBA n) : Prop :=
  T.CanonicalTripleExact ∧ ∀ n : ℤ,
    letI := (XA n).finite
    letI := (XB n).finite
    letI := (AB n).finite
    letI := (XA (n+1)).finite
    (∃ f : FieldMixedHodgeMorphism (XA n).mixed (XB n).mixed,
      f.linear = (T.canonicalJStar n).hom) ∧
    (∃ f : FieldMixedHodgeMorphism (XB n).mixed (AB n).mixed,
      f.linear = (T.canonicalIStar n).hom) ∧
    (∃ f : FieldMixedHodgeMorphism (AB n).mixed (XA (n+1)).mixed,
      f.linear = (T.canonicalTripleBoundary n).hom)

end AlgebraicClosedTriple
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
