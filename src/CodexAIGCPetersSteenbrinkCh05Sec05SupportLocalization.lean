import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMHSStatements
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# Peters–Steenbrink Chapter V §5.5.1, Corollary 5.50

Algebraic closed support Z⊆X, its honest open complement U, and
the associated relative cochain cone H_Z^k(X)=H^k(X,U) are kept
distinct from compact support H_c^k(U).  The localization sequence
uses canonical maps in singular cohomology, not an abstract extension.

The MHS assertions below are existential pending the actual
filtered cohomological descent construction. They are not claims
that every arbitrary MHS on these cohomology groups is compatible.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory TopologicalSpace
open CodexAIGC.MixedHodge

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

/-- A *genuine* algebraic pair (X,Z) with Z closed and with
U=X\Z represented by an actual scheme-theoretic open immersion.
Complex points and the topological complement agree. -/
structure AlgebraicClosedSupport
    (X : ComplexVariety) (AX : Analytification X) where
  closed : ComplexVariety
  Aclosed : Analytification closed
  closedAlgebraic : closed.scheme ⟶ X.scheme
  closedOver : closedAlgebraic ≫ X.toBase = closed.toBase
  closedImmersion : AlgebraicGeometry.IsClosedImmersion closedAlgebraic
  closedAnalytic : Aclosed.space ⟶ AX.space
  closedPoints : ∀ z : Aclosed.space,
    (AX.pointEquiv (closedAnalytic z)).val =
      (Aclosed.pointEquiv z).val ≫ closedAlgebraic
  closedImage : IsClosed (Set.range closedAnalytic)
  openVariety : ComplexVariety
  Aopen : Analytification openVariety
  openAlgebraic : openVariety.scheme ⟶ X.scheme
  openOver : openAlgebraic ≫ X.toBase = openVariety.toBase
  openImmersion : AlgebraicGeometry.IsOpenImmersion openAlgebraic
  complementHomeomorphism :
    Aopen.space ≃ₜ {x : AX.space // x ∉ Set.range closedAnalytic}
  openPoints : ∀ u : Aopen.space,
    (AX.pointEquiv (complementHomeomorphism u).val).val =
      (Aopen.pointEquiv u).val ≫ openAlgebraic

/-- The canonical continuous inclusion U(C)↪X(C), exactly compatible
with the actual scheme open immersion. -/
def AlgebraicClosedSupport.openMap
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) :
    P.Aopen.space ⟶ AX.space :=
  TopCat.ofHom
    ⟨(fun u : P.Aopen.space => (P.complementHomeomorphism u).val),
      continuous_subtype_val.comp P.complementHomeomorphism.continuous⟩

/-- Actual supported cohomology H^k_Z(X;Q)=H^k(X,U;Q). -/
abbrev AlgebraicClosedSupport.supportCohomology
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) (k : ℤ) : ModuleCat ℚ :=
  relativeSingularCohomology P.openMap k

/-- The first natural map in the localization long exact sequence,
induced by the real mapping-cone projection. -/
def AlgebraicClosedSupport.supportToOrdinary
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) (k : ℤ) :
    P.supportCohomology k ⟶ AbsoluteBetti AX.space k :=
  relativeToAbsolute P.openMap k

/-- The second natural map, induced by restriction to the open. -/
def AlgebraicClosedSupport.ordinaryToOpen
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) (k : ℤ) :
    AbsoluteBetti AX.space k ⟶ AbsoluteBetti P.Aopen.space k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map
    (singularCochainPullback P.openMap)

/-- Corollary 5.50, the genuine localization long exact sequence.
The connecting maps must be constructed from the same signed cone;
exactness is explicitly deferred, not supplied as arbitrary points. -/
structure AlgebraicClosedSupport.LocalizationExact
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) where
  connecting : ∀ k : ℤ,
    AbsoluteBetti P.Aopen.space k ⟶ P.supportCohomology (k+1)
  exact_at_X : ∀ k : ℤ,
    Function.Exact (P.supportToOrdinary k).hom (P.ordinaryToOpen k).hom
  exact_at_U : ∀ k : ℤ,
    Function.Exact (P.ordinaryToOpen k).hom (connecting k).hom
  exact_at_support : ∀ k : ℤ,
    Function.Exact (connecting k).hom (P.supportToOrdinary (k+1)).hom

/-- Corollary 5.50 (topological portion): localization exactness
for actual algebraically defined closed supports. -/
theorem corollary_5_50_localization
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) :
    Nonempty P.LocalizationExact := by
  sorry

/-- Corollary 5.50 (mixed Hodge portion): compatible MHS on
the three *actual* cohomology carriers, including the prescribed
support→ordinary and ordinary→open maps in every degree.
The additional connecting-map MHS compatibility is a separate
filtered mapping-cone obligation. -/
structure AlgebraicClosedSupport.LocalizationMixed
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) where
  exact : P.LocalizationExact
  supported : ∀ k : ℤ, FiniteDimensional ℚ (P.supportCohomology k)
  supportedMHS : ∀ k : ℤ,
    letI := supported k
    FieldMixedHodgeStructure ℚ (P.supportCohomology k)
  absoluteMHS : ∀ k : ℤ, AbsoluteMixed AX.space k
  openMHS : ∀ k : ℤ, AbsoluteMixed P.Aopen.space k
  supportToOrdinaryMorphism : ∀ k : ℤ,
    letI := supported k
    letI := (absoluteMHS k).finite
    ∃ g : FieldMixedHodgeMorphism
      (supportedMHS k) (absoluteMHS k).mixed,
        g.linear = (P.supportToOrdinary k).hom
  ordinaryToOpenMorphism : ∀ k : ℤ,
    letI := (absoluteMHS k).finite
    letI := (openMHS k).finite
    ∃ g : FieldMixedHodgeMorphism
      (absoluteMHS k).mixed (openMHS k).mixed,
        g.linear = (P.ordinaryToOpen k).hom

/-- Corollary 5.50 (MHS structure statement) relative to genuine
algebraic and analytic closed/open geometry. -/
theorem corollary_5_50_mixed
    {X : ComplexVariety} {AX : Analytification X}
    (P : AlgebraicClosedSupport X AX) :
    Nonempty P.LocalizationMixed := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
