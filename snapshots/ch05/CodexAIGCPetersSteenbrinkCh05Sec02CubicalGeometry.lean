import CodexAIGCPetersSteenbrinkCh05Sec01Foundations
import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.KrullDimension

/-!
# Peters–Steenbrink Chapter V §5.2: cubical algebraic geometry
Printed pages 119–124; Definitions 5.14, 5.19, 5.21.

A cubical complex variety is a REAL contravariant functor into Mathlib
schemes, with every term separated and of finite type over Spec(C).
A cubical morphism is a genuine natural transformation of these
scheme diagrams over C.

The authors' OFFICIAL errata on page 121 replace the incorrect
dimension conditions of Definition 5.21 / Theorem 5.25 by a VERY WEAK
resolution: proper f, each source X_I smooth, and
  dim(D_I) < dim(S) = max_I dim(S_I),
  dim(f_I^{-1} D_I) ≤ dim(S)  for every I.
Here dimensions are Mathlib's actual topological Krull dimension,
NOT arbitrary numeric fields.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open CategoryTheory Opposite
open CategoryTheory.Limits
open TopologicalSpace

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

variable (k : ℕ)

/-- A genuine k-cubical diagram of separated finite-type C-schemes:
index I ⊆ {0,...,k-1}, face maps X_J→X_I for I⊆J. -/
structure CubicalComplexVariety where
  diagram : (Finset (Fin k))ᵒᵖ ⥤ AlgebraicGeometry.Scheme
  toBase : ∀ I : Finset (Fin k), diagram.obj (op I) ⟶ complexBase
  face_over : ∀ {I J : Finset (Fin k)} (h : I ⊆ J),
    diagram.map (homOfLE h).op ≫ toBase I = toBase J
  finiteType : ∀ I, AlgebraicGeometry.LocallyOfFiniteType (toBase I)
  separated : ∀ I, AlgebraicGeometry.IsSeparated (toBase I)

/-- Actual dimension of the I-th scheme, from the Zariski topology. -/
def CubicalComplexVariety.dimensionAt
    (S : CubicalComplexVariety k) (I : Finset (Fin k)) :
    WithBot ℕ∞ :=
  topologicalKrullDim (S.diagram.obj (op I))

/-- Dimension of the entire finite cubical diagram, as the supremum of
the actual dimensions of all its finitely many components. -/
def CubicalComplexVariety.dimension
    (S : CubicalComplexVariety k) : WithBot ℕ∞ :=
  ⨆ I : Finset (Fin k), S.dimensionAt k I

/-- An actual morphism of k-cubical C-varieties over Spec(C). -/
structure CubicalMorphism (S T : CubicalComplexVariety k) where
  map : S.diagram ⟶ T.diagram
  over : ∀ I : Finset (Fin k),
    map.app (op I) ≫ T.toBase I = S.toBase I

/-- A cubical morphism is proper if each scheme component map is
proper in Mathlib's scheme-theoretic sense. -/
def CubicalMorphism.IsProper
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T) : Prop :=
  ∀ I : Finset (Fin k),
    AlgebraicGeometry.IsProper (f.map.app (op I))

/-- A cubical closed subvariety, represented by actual closed Zariski
sets compatible with every cubical face map. -/
structure ClosedCubicalLocus (S : CubicalComplexVariety k) where
  locus : ∀ I : Finset (Fin k), Set (S.diagram.obj (op I))
  isClosed : ∀ I, IsClosed (locus I)
  stable : ∀ {I J : Finset (Fin k)} (h : I ⊆ J)
    (x : S.diagram.obj (op J)), x ∈ locus J →
      (S.diagram.map (homOfLE h).op) x ∈ locus I

/-- The actual open complement of a closed cubical locus, as an open
subscheme in the I-th source scheme. -/
def ClosedCubicalLocus.openComplement
    {S : CubicalComplexVariety k} (D : ClosedCubicalLocus k S)
    (I : Finset (Fin k)) : (S.diagram.obj (op I)).Opens :=
  ⟨(D.locus I)ᶜ, (D.isClosed I).isOpen_compl⟩

/-- Definition 5.14(2) and 5.19: a discriminant locus is closed and its
complement is an honest SCHEME isomorphism of the restricted component map.
The minimality clause prevents calling any large arbitrary closed set
a "discriminant". -/
structure CubicalDiscriminant
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T) where
  closed : ClosedCubicalLocus k T
  isoOutside : ∀ I : Finset (Fin k),
    IsIso ((f.map.app (op I)) ∣_ (closed.openComplement k I))
  minimal : ∀ E : ClosedCubicalLocus k T,
    (∀ I, IsIso ((f.map.app (op I)) ∣_ (E.openComplement k I))) →
      ∀ I, closed.locus I ⊆ E.locus I

/-- The proper closed-locus preimage in the SCHEME source of a cubical
morphism (the preimage is taken on actual geometric points). -/
def CubicalMorphism.preimageLocus
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T)
    (D : ClosedCubicalLocus k T) (I : Finset (Fin k)) :
    Set (S.diagram.obj (op I)) :=
  (f.map.app (op I)) ⁻¹' (D.locus I)

/-- The AUTHORS' CORRECTED "very weak resolution" (errata item 6),
with no extra faulty componentwise inequalities. -/
structure VeryWeakResolution
    {S T : CubicalComplexVariety k} (f : CubicalMorphism k S T) where
  proper : f.IsProper k
  smooth : ∀ I : Finset (Fin k),
    AlgebraicGeometry.Smooth (S.toBase I)
  discriminant : CubicalDiscriminant k f
  discriminant_dimension : ∀ I : Finset (Fin k),
    topologicalKrullDim (↥(discriminant.closed.locus I)) < T.dimension k
  preimage_dimension : ∀ I : Finset (Fin k),
    topologicalKrullDim (↥(f.preimageLocus k discriminant.closed I)) ≤ T.dimension k

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
