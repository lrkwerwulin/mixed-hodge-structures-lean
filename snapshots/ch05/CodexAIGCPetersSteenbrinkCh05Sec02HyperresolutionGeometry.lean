import CodexAIGCPetersSteenbrinkCh05Sec02VeryWeakResolution
import Mathlib.Topology.KrullDimension

/-!
Chapter V §5.2, Theorem 5.26, official erratum: geometric half.
The output is an actual (n+1)-cubical complex scheme with
X_empty isomorphic to the original Y; every nonempty X_I is smooth;
all face-to-root maps are proper; and for every m in I the corrected
numerical condition is dim X_I <= n - m.

Unlike the false printed bound dim X_I <= n-|I|+1, this is a bound
for EACH index member; e.g. if {n} ⊆ I, dim X_I <=0. The full theorem
also asserts descent and SNC boundary, which are separate output data.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Original (Y,T): actual finite-type complex scheme Y and a closed
cubical subvariety T, with the complement dense. -/
structure DenseOpenPair (n : ℕ) where
  Y : CubicalComplexVariety 0
  T : ClosedCubicalSubvariety 0 Y
  dimension : Y.dimension 0 = (n : WithBot ℕ∞)
  dense : Dense ((Set.range (T.inclusion.map.app (op ∅)))ᶜ)

/-- Corrected geometric cubical hyperresolution of a dimension-n variety.
All components and face maps come from one actual cubical scheme functor. -/
structure HyperresolutionGeometry (n : ℕ) (Y : CubicalComplexVariety 0) where
  cubical : CubicalComplexVariety (n+1)
  root : cubical.diagram.obj (op ∅) ≅ Y.diagram.obj (op ∅)
  root_over : root.hom ≫ Y.toBase ∅ = cubical.toBase ∅
  smooth_nonempty : ∀ I : Finset (Fin (n+1)), I.Nonempty →
    AlgebraicGeometry.Smooth (cubical.toBase I)
  proper_faces : ∀ I : Finset (Fin (n+1)), I.Nonempty →
    AlgebraicGeometry.IsProper
      (cubical.diagram.map (homOfLE (Finset.empty_subset I)).op)
  corrected_bound : ∀ (I : Finset (Fin (n+1))) (m : Fin (n+1)),
    m ∈ I →
      cubical.dimensionAt (n+1) I ≤
        ((n-m.val : ℕ) : WithBot ℕ∞)

/-- Theorem 5.26, geometric component, conditional ONLY on the standard
finite-type pair data. The full canonical-descent/SNC conclusion
is a separate theorem interface, not supplied as an input here. -/
theorem theorem_5_26_geometric (n : ℕ) (P : DenseOpenPair n) :
    Nonempty (HyperresolutionGeometry n P.Y) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec02
