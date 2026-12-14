import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import CodexAIGCPetersSteenbrinkCh05Sec03HodgeCharacter
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Homeomorph.Defs

/-!
# Peters–Steenbrink Chapter V §5.5.2: compact support
Definition 5.52, Corollary 5.50, Proposition 5.54.

The *actual* compactly supported cohomology is
  H_c^k(U;Q) := H^k(X,T;Q)
for a genuine compactification X of U with boundary T=X\U.
It is NOT H^k(X, j_*Q_U). The MHS is on the same real relative
cochain carrier, not a copy with an unconstrained graded vector space.

For closed support Z⊆X the different (important) object is
  H_Z^k(X;Q) = H^k(X, X\Z;Q).
The two pairs have different second entries, even though both use
the same actual mapping-cone construction.

Independence of the chosen compactification, open/closed distinguished
triangles, and the scissor relation are separate theorems.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open CategoryTheory TopologicalSpace
open CodexAIGC.MixedHodge
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- Corollary 5.50: genuine cohomology with SUPPORTS in the
closed set Z; the second entry is the OPEN complement X\Z. -/
def cohomologyWithSupports
    (X : TopCat) (Z : Set X) (k : ℤ) : ModuleCat ℚ :=
  relativeSingularCohomology
    (TopCat.ofHom
      ⟨(fun z : {x : X // x ∉ Z} => (z.val : X)), continuous_subtype_val⟩) k

/-- A genuine projective/compact algebraic ambient variety with a
closed boundary subscheme and homeomorphism of its open complement
onto the given variety U(C). Every map is constrained by actual
complex-valued scheme points, not an unrelated topological model. -/
structure CompactificationPresentation
    (U : ComplexVariety) (AU : Analytification U) where
  ambient : ComplexVariety
  Aambient : Analytification ambient
  ambientCompact : CompactSpace Aambient.space
  boundary : ComplexVariety
  Aboundary : Analytification boundary
  algebraicInclusion : boundary.scheme ⟶ ambient.scheme
  inclusionOver : algebraicInclusion ≫ ambient.toBase = boundary.toBase
  closedImmersion : AlgebraicGeometry.IsClosedImmersion algebraicInclusion
  analyticInclusion : Aboundary.space ⟶ Aambient.space
  analyticPoints : ∀ x : Aboundary.space,
    (Aambient.pointEquiv (analyticInclusion x)).val =
      (Aboundary.pointEquiv x).val ≫ algebraicInclusion
  boundaryImageClosed : IsClosed (Set.range analyticInclusion)
  openHomeomorphism :
    AU.space ≃ₜ {x : Aambient.space // x ∉ Set.range analyticInclusion}

/-- The actual algebraic morphism of the boundary into its compact ambient
variety, compatible with the chosen Euclidean analytifications. -/
def CompactificationPresentation.boundaryMorphism
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) : AnalyticAlgebraicMorphism where
  source := P.boundary
  target := P.ambient
  sourceAnalytic := P.Aboundary
  targetAnalytic := P.Aambient
  algebraic := P.algebraicInclusion
  over := P.inclusionOver
  analytic := P.analyticInclusion
  points := P.analyticPoints

/-- Definition 5.52: actual H^k(X,T;Q) as the selected compact-support
cohomology model of U, using true continuous singular cochains. -/
abbrev CompactificationPresentation.compactSupportCohomology
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℤ) : ModuleCat ℚ :=
  relativeSingularCohomology P.analyticInclusion k

/-- An MHS on the genuine compact-support cohomology. The carrier is
the actual mapping-cone homology for the selected compactification. -/
structure CompactificationPresentation.CompactMixed
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℤ) where
  finite : FiniteDimensional ℚ (P.compactSupportCohomology k)
  mixed : letI := finite
    FieldMixedHodgeStructure ℚ (P.compactSupportCohomology k)

/-- The source mixed structure on H_c^k(U) is inherited from
H^k(X,T), not from H^k(X,j_*Q). -/
def CompactificationPresentation.fromRelative
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℤ)
    (H : RelativeMixed P.boundaryMorphism k) :
    P.CompactMixed k where
  finite := H.finite
  mixed := H.mixed

/-- Definition 5.52 existence of MHS for compact supports, conditional
on an ACTUAL chosen compactification. The relative cone MHS existence
is already the identified separate proof obligation, not assumed here
as a free property of a vector space. -/
theorem definition_5_52
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℤ) :
    Nonempty (P.CompactMixed k) := by
  obtain ⟨H⟩ := proposition_5_46_mixed P.boundaryMorphism k
  exact ⟨P.fromRelative k H⟩

/-- Proposition 5.54 (existence form): the source's canonical
mixed structure has weights in [0,k]. In the current incomplete
canonical-construction interface we assert EXISTENCE of a suitable
mixed structure, not the false statement that EVERY arbitrarily
chosen MHS on the relative cone has this numerical restriction. -/
theorem proposition_5_54_weight
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℕ) :
    ∃ H : P.CompactMixed k,
      ∀ m : ℤ,
        (¬Subsingleton (letI := H.finite; H.mixed.weight.Graded m)) →
          0 ≤ m ∧ m ≤ (k : ℤ) := by
  sorry

/-- The source's compactification independence requires an actual
algebraic common refinement and a canonical induced map on
relative cochains. This asserts existence of a compatible
cohomology isomorphism, and is not built into the definition. -/
theorem compactification_independence
    {U : ComplexVariety} {AU : Analytification U}
    (P Q : CompactificationPresentation U AU) (k : ℤ) :
    Nonempty (P.compactSupportCohomology k ≅
      Q.compactSupportCohomology k) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
