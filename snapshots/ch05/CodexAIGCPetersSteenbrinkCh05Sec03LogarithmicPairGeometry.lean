import CodexAIGCPetersSteenbrinkCh04Sec01Statements
import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Peters–Steenbrink Chapter V, Definition 5.31 (three parts)

The original source ALLOWS the boundary to contain entire irreducible
components of a smooth compact variety. Restricting to an ordinary
simple-normal-crossings divisor is not sufficient for Chapter V.

Here a logarithmic pair is a genuine smooth proper complex scheme,
with a chosen algebraic closed subvariety whose set of complex points
is exactly the disjoint union of whole clopen components and the
support of a genuine Chapter-IV algebraic SNC divisor.

Morphisms must pull back the TARGET BOUNDARY into the SOURCE
BOUNDARY. The semisimplicial object is an actual collection of such
morphisms satisfying strict simplicial identities on scheme AND
analytic maps. No arbitrary functor with unrelated boundary sets.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory Opposite TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Definition 5.31(1), full-component-friendly log pair.
Every point of the algebraic boundary is either on a whole
connected component or on a genuine simple-normal-crossings divisor. -/
structure AlgebraicLogarithmicPair where
  ambient : SmoothVariety
  proper : AlgebraicGeometry.IsProper ambient.toBase
  boundaryScheme : AlgebraicGeometry.Scheme
  boundaryInclusion : boundaryScheme ⟶ ambient.scheme
  boundaryClosed : AlgebraicGeometry.IsClosedImmersion boundaryInclusion
  wholeComponents : Set ambient.analytic.space
  wholeOpen : IsOpen wholeComponents
  wholeClosed : IsClosed wholeComponents
  snc : AlgebraicSNCDivisor ambient
  disjoint : Disjoint wholeComponents snc.analytic.support
  boundary_points : ∀ x : ambient.analytic.space,
    (∃ p : ComplexPoint (boundaryInclusion ≫ ambient.toBase),
      p.val ≫ boundaryInclusion = (ambient.points x).val) ↔
    x ∈ wholeComponents ∪ snc.analytic.support

/-- The actual analytic support of the algebraic closed boundary. -/
def AlgebraicLogarithmicPair.boundarySupport
    (P : AlgebraicLogarithmicPair) : Set P.ambient.analytic.space :=
  P.wholeComponents ∪ P.snc.analytic.support

/-- Definition 5.31(2): the algebraic/holomorphic map of log pairs.
The preimage condition f^-1(D_target) ⊆ D_source is stated on
complex points of genuine closed subschemes. -/
structure AlgebraicLogarithmicPairMorphism
    (P Q : AlgebraicLogarithmicPair) where
  map : VarietyMorphism P.ambient Q.ambient
  boundaryPreserves : ∀ x : P.ambient.analytic.space,
    map.analyticMap x ∈ Q.boundarySupport →
      x ∈ P.boundarySupport

/-- Definition 5.31(3), genuinely semisimplicial logarithmic pairs.
Faces compose both as scheme maps and as continuous maps.
Functoriality is NOT a freely supplied identification of cohomology. -/
structure SemisimplicialLogarithmicPairs where
  level : SemiSimplexCategory → AlgebraicLogarithmicPair
  face : ∀ {i j : SemiSimplexCategory} (f : i ⟶ j),
    AlgebraicLogarithmicPairMorphism (level j) (level i)
  faceScheme_id : ∀ i : SemiSimplexCategory,
    (face (𝟙 i)).map.algebraic = 𝟙 (level i).ambient.scheme
  faceScheme_comp : ∀ {i j k : SemiSimplexCategory}
    (f : i ⟶ j) (g : j ⟶ k),
    (face (f ≫ g)).map.algebraic =
      (face g).map.algebraic ≫ (face f).map.algebraic
  faceAnalytic_id : ∀ i : SemiSimplexCategory,
    (face (𝟙 i)).map.analyticMap = 𝟙 (level i).ambient.analytic.space
  faceAnalytic_comp : ∀ {i j k : SemiSimplexCategory}
    (f : i ⟶ j) (g : j ⟶ k),
    (face (f ≫ g)).map.analyticMap =
      (face g).map.analyticMap ≫ (face f).map.analyticMap

/-- The boundary support of a log-pair morphism is contravariantly
stable, exactly as required by Definition 5.31(2). -/
theorem AlgebraicLogarithmicPairMorphism.preimage_boundary
    {P Q : AlgebraicLogarithmicPair}
    (f : AlgebraicLogarithmicPairMorphism P Q) :
    f.map.analyticMap ⁻¹' Q.boundarySupport ⊆ P.boundarySupport := by
  intro x hx
  exact f.boundaryPreserves x hx

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
