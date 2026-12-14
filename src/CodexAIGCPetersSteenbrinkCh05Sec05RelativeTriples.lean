import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMixedStatements
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Peters–Steenbrink Chapter V §5.5.1: Observation 5.49,
# Corollary 5.51, exact sequence of a triple (X,A,B)

The source assumes actual closed algebraic inclusions B⊆A⊆X,
not arbitrary pairs of topological spaces. We construct concrete
relative cochain objects C*(X,A), C*(X,B), C*(A,B) from the
existing signed mapping cones on rational singular cochains.

The induced arrows are required at the COCHAIN level, with
their actual naturality conditions relative to the projections
from the mapping cones. Thus the long exact sequence cannot be
manufactured from three unrelated vector spaces.
Proofs of the canonical cone-morphism construction, LES,
and MHS compatibility are deferred; geometric canonicality of
Deligne MHS is not assumed to follow from independent filtrations.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory Opposite

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- An actual triple of complex varieties, with three closed
immersions and commutative scheme AND analytic inclusion maps. -/
structure AlgebraicClosedTriple where
  X : ComplexVariety
  A : ComplexVariety
  B : ComplexVariety
  AX : Analytification X
  AA : Analytification A
  AB : Analytification B
  incBA : AlgebraicAnalyticMap B A AB AA
  incAX : AlgebraicAnalyticMap A X AA AX
  incBX : AlgebraicAnalyticMap B X AB AX
  BAclosed : AlgebraicGeometry.IsClosedImmersion incBA.algebraic
  AXclosed : AlgebraicGeometry.IsClosedImmersion incAX.algebraic
  BXclosed : AlgebraicGeometry.IsClosedImmersion incBX.algebraic
  algebraic_comp : incBA.algebraic ≫ incAX.algebraic = incBX.algebraic
  analytic_comp : incBA.analytic ≫ incAX.analytic = incBX.analytic

/-- Actual H^k(X,A;Q) computed by the genuine mapping cone. -/
abbrev AlgebraicClosedTriple.HXA (T : AlgebraicClosedTriple) (k : ℤ) :=
  relativeSingularCohomology T.incAX.analytic k

/-- Actual H^k(X,B;Q) computed by the genuine mapping cone. -/
abbrev AlgebraicClosedTriple.HXB (T : AlgebraicClosedTriple) (k : ℤ) :=
  relativeSingularCohomology T.incBX.analytic k

/-- Actual H^k(A,B;Q) computed by the genuine mapping cone. -/
abbrev AlgebraicClosedTriple.HAB (T : AlgebraicClosedTriple) (k : ℤ) :=
  relativeSingularCohomology T.incBA.analytic k

/-- The cochain representatives of j*: H*(X,A)→H*(X,B) and
i*: H*(X,B)→H*(A,B). The two projections give concrete
identifications of their ambient components. -/
structure AlgebraicClosedTriple.RelativeTriangleMaps
    (T : AlgebraicClosedTriple) where
  jComplex : relativeSingularCochainComplex T.incAX.analytic ⟶
    relativeSingularCochainComplex T.incBX.analytic
  iComplex : relativeSingularCochainComplex T.incBX.analytic ⟶
    relativeSingularCochainComplex T.incBA.analytic
  jAmbient : jComplex ≫
      relativeToAbsoluteCochain T.incBX.analytic =
    relativeToAbsoluteCochain T.incAX.analytic
  iAmbient : iComplex ≫
      relativeToAbsoluteCochain T.incBA.analytic =
    relativeToAbsoluteCochain T.incBX.analytic ≫
      singularCochainPullback T.incAX.analytic

/-- The actual map H^k(X,A)→H^k(X,B), computed from the
specific chain map jComplex. -/
def AlgebraicClosedTriple.RelativeTriangleMaps.jStar
    {T : AlgebraicClosedTriple} (M : T.RelativeTriangleMaps) (k : ℤ) :
    T.HXA k ⟶ T.HXB k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map M.jComplex

/-- The actual map H^k(X,B)→H^k(A,B). -/
def AlgebraicClosedTriple.RelativeTriangleMaps.iStar
    {T : AlgebraicClosedTriple} (M : T.RelativeTriangleMaps) (k : ℤ) :
    T.HXB k ⟶ T.HAB k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map M.iComplex

/-- Corollary 5.51: the exactness conditions on actual relative
cohomology groups, with the prescribed j* and i* maps. -/
structure AlgebraicClosedTriple.RelativeTripleExact
    (T : AlgebraicClosedTriple) (M : T.RelativeTriangleMaps) where
  connecting : ∀ k : ℤ, T.HAB k ⟶ T.HXA (k+1)
  exact_XB : ∀ k : ℤ,
    Function.Exact (M.jStar k).hom (M.iStar k).hom
  exact_AB : ∀ k : ℤ,
    Function.Exact (M.iStar k).hom (connecting k).hom
  exact_XA : ∀ k : ℤ,
    Function.Exact (connecting k).hom (M.jStar (k+1)).hom

/-- Observation 5.49 and the cohomological half of Corollary 5.51.
This is a construction/exactness target for the CANONICAL maps
from the two compatible mapping-cone squares, not an assumption
that arbitrary chosen arrows happen to be exact. -/
theorem corollary_5_51_topological
    (T : AlgebraicClosedTriple) :
    ∃ M : T.RelativeTriangleMaps, Nonempty (T.RelativeTripleExact M) := by
  sorry

/-- The *full* Corollary 5.51 also requires the localization
long exact sequence to be one of actual MHS morphisms, including
the connecting homomorphism. The underlying maps are fixed by
the genuine triangle of relative singular cochain complexes. -/
structure AlgebraicClosedTriple.RelativeTripleMixed
    (T : AlgebraicClosedTriple) (M : T.RelativeTriangleMaps) where
  exact : T.RelativeTripleExact M
  XA : ∀ k : ℤ, MixedStructureOnRelative T.incAX k
  XB : ∀ k : ℤ, MixedStructureOnRelative T.incBX k
  AB : ∀ k : ℤ, MixedStructureOnRelative T.incBA k
  jMixed : ∀ k : ℤ,
    letI := (XA k).finite
    letI := (XB k).finite
    ∃ g : FieldMixedHodgeMorphism (XA k).mixed (XB k).mixed,
      g.linear = (M.jStar k).hom
  iMixed : ∀ k : ℤ,
    letI := (XB k).finite
    letI := (AB k).finite
    ∃ g : FieldMixedHodgeMorphism (XB k).mixed (AB k).mixed,
      g.linear = (M.iStar k).hom
  connectingMixed : ∀ k : ℤ,
    letI := (AB k).finite
    letI := (XA (k+1)).finite
    ∃ g : FieldMixedHodgeMorphism (AB k).mixed (XA (k+1)).mixed,
      g.linear = (exact.connecting k).hom

/-- Corollary 5.51 (MHS compatibility): the actual cone-derived
long exact sequence of a closed algebraic triple consists of
mixed Hodge morphisms. The Deligne filtered-cone and proper
comparison proofs remain deferred. -/
theorem corollary_5_51_mixed
    (T : AlgebraicClosedTriple) :
    ∃ M : T.RelativeTriangleMaps, Nonempty (T.RelativeTripleMixed M) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
