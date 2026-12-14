import CodexAIGCContinuousSingularCochainPresheaf
import CodexAIGCRelativeConeProjection
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Peters–Steenbrink Chapter V §5.5: actual relative singular cochains

A continuous map i:U→V gives the *canonical* cochain map
C•(V,Q) → C•(U,Q), not an arbitrary cochain morphism. The
relative cochain complex is exactly Cone(i*)[-1], in actual
CochainComplex (ModuleCat Q) ℤ, with signed differential from
Mathlib mappingCone.

The semisimplicial cochains are those of the project's
`ContinuousSingular.continuousCochainFunctor`, backed by Mathlib's
singular-chain functor and true duality. The comparison between
singular cohomology and derived constant-sheaf hypercohomology is
a separate existing/project interface.

No smoothness, properness or MHS is needed for these topological definitions.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

open CategoryTheory Opposite
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.ContinuousSingular

/-- Actual rational singular cochain complex in nonnegative cohomological degrees. -/
def singularCochainsNat (V : TopCat) :
    CochainComplex (ModuleCat ℚ) ℕ :=
  (continuousCochainFunctor ℚ).obj (op V)

/-- Functorial actual pullback of continuous singular cochains. -/
def singularCochainPullbackNat {U V : TopCat} (i : U ⟶ V) :
    singularCochainsNat V ⟶ singularCochainsNat U :=
  (continuousCochainFunctor ℚ).map i.op

/-- The standard extension of a nonnegative cochain complex by zero to all
integer cohomological degrees. -/
def singularCochains (V : TopCat) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℚ)).obj
    (singularCochainsNat V)

/-- The genuine continuous pullback on integer-graded singular cochains. -/
def singularCochainPullback {U V : TopCat} (i : U ⟶ V) :
    singularCochains V ⟶ singularCochains U :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat ℚ)).map
    (singularCochainPullbackNat i)

/-- Actual relative rational singular cochains: Cone(C*(V)→C*(U))[-1]. -/
def relativeSingularCochainComplex {U V : TopCat} (i : U ⟶ V) :
    CochainComplex (ModuleCat ℚ) ℤ :=
  (CochainComplex.mappingCone (singularCochainPullback i))⟦(-1 : ℤ)⟧

/-- Actual H^k(V,U;Q), computed on the genuine relative singular cochain complex. -/
abbrev relativeSingularCohomology {U V : TopCat}
    (i : U ⟶ V) (k : ℤ) : ModuleCat ℚ :=
  (relativeSingularCochainComplex i).homology k

/-- The cochain-level projection C*(V,U)→C*(V) is the genuine
shifted mapping-cone projection of the existing relative cone theory. -/
def relativeToAbsoluteCochain {U V : TopCat} (i : U ⟶ V) :
    relativeSingularCochainComplex i ⟶ singularCochains V :=
  CodexAIGC.RelativeConeProjection.projection (singularCochainPullback i)

/-- Relative cohomology maps to ordinary singular cohomology via the
actual induced map on homology from the cone projection. -/
def relativeToAbsolute {U V : TopCat} (i : U ⟶ V) (k : ℤ) :
    relativeSingularCohomology i k ⟶ (singularCochains V).homology k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (.up ℤ) k).map
    (relativeToAbsoluteCochain i)

/-- The topological compactification model U=V\T is a genuine open
subspace, with closed T and its continuous inclusion into V. -/
structure CompactificationBoundary (V : TopCat) where
  boundary : Set V
  boundaryClosed : IsClosed boundary

/-- Actual compact-support cohomology model H_c^k(U):=H^k(V,T),
not RΓ(V,j_* Q) (which generally gives ordinary cohomology).
The compactification-independence theorem requires V compact and
algebraic/proper comparisons, and is stated separately. -/
abbrev compactSupportViaPair {V : TopCat}
    (T : CompactificationBoundary V) (k : ℤ) : ModuleCat ℚ :=
  relativeSingularCohomology
    (TopCat.ofHom
      ⟨(fun t : T.boundary => (t.val : V)), continuous_subtype_val⟩) k

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05
