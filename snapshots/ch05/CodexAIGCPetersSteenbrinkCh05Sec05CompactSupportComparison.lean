import CodexAIGCPetersSteenbrinkCh05Sec05CompactSupportStatements
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeSingularCochains
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Peters–Steenbrink Chapter V §5.5.2, the missing half of Proposition 5.54

The natural arrow H_c^k(U;ℚ) → H^k(U;ℚ) is not the map
H^k(X,T) → H^k(X). The latter must be followed by restriction
along U ↪ X. Both arrows here come from actual singular cochain maps.

This statement formalizes the honest underlying natural arrow.
The theorem now requires a CERTIFIED algebraic open immersion and
its compatibility with the topology: merely choosing a homeomorphism
of the complement is not an algebraic compactification.
Hodge compatibility is deferred; the existence formulation avoids
asserting that arbitrary, independently chosen MHS filtrations are
canonically compatible. Identifying these models with the unique
Deligne/derived-sheaf mixed Hodge theory remains an explicit gap.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
open CategoryTheory TopologicalSpace
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- The actual continuous inclusion U(C) ↪ X(C), obtained from
the compactification's open-complement homeomorphism. -/
def CompactificationPresentation.analyticOpenInclusion
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) :
    AU.space ⟶ P.Aambient.space :=
  TopCat.ofHom
    ⟨(fun u : AU.space => (P.openHomeomorphism u).val),
      continuous_subtype_val.comp P.openHomeomorphism.continuous⟩

/-- The actual map H^k(X,T;Q) → H^k(U;Q), obtained by composing
the relative-to-ambient map with cohomological restriction U ↪ X.
The source is the genuine signed mapping cone for (X,T). -/
def CompactificationPresentation.compactSupportToOrdinary
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) (k : ℤ) :
    P.compactSupportCohomology k ⟶ AbsoluteBetti AU.space k :=
  (relativeToAbsolute P.analyticInclusion k) ≫
    ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map
      (singularCochainPullback P.analyticOpenInclusion))

/-- An algebraically certified compactification presentation. In addition
to the topological identification of U with the open complement, this
requires an ACTUAL scheme-theoretic open immersion and the equality
of its action on C-valued points with the analytic inclusion.
Properness is imposed on the algebraic ambient, not inferred from
a freely chosen compact topological realization. -/
structure AlgebraicallyCertifiedCompactification
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU) where
  proper : AlgebraicGeometry.IsProper P.ambient.toBase
  openAlgebraic : U.scheme ⟶ P.ambient.scheme
  openOver : openAlgebraic ≫ P.ambient.toBase = U.toBase
  openImmersion : AlgebraicGeometry.IsOpenImmersion openAlgebraic
  analyticAgrees : ∀ u : AU.space,
    (P.Aambient.pointEquiv (P.analyticOpenInclusion u)).val =
      (AU.pointEquiv u).val ≫ openAlgebraic

/-- Proposition 5.54, both assertions together. On H_c^k(U)
only weights between 0 and k occur; the *specified* cochain map
to H^k(U) is realized by a genuine morphism of mixed Hodge
structures. The existence clause is essential: an arbitrary MHS
on the target or source need not make this map Hodge-compatible.

The remaining gap is proving that the choices are canonically
the Deligne mixed Hodge structures, rather than merely existential. -/
theorem proposition_5_54_full
    {U : ComplexVariety} {AU : Analytification U}
    (P : CompactificationPresentation U AU)
    (_cert : AlgebraicallyCertifiedCompactification P) (k : ℕ) :
    ∃ (Hc : P.CompactMixed k) (Hu : AbsoluteMixed AU.space k),
      (letI := Hc.finite
       letI := Hu.finite
       (∀ m : ℤ, ¬ Subsingleton (Hc.mixed.weight.Graded m) →
          0 ≤ m ∧ m ≤ (k : ℤ)) ∧
       ∃ g : FieldMixedHodgeMorphism Hc.mixed Hu.mixed,
         g.linear = (P.compactSupportToOrdinary k).hom) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
