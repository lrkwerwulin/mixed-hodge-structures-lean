import CodexAIGCPetersSteenbrinkCh04Foundations
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! The normal-crossings boundary data shared by Chapters IV and V. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Normal crossings: locally the support is a union of coordinate hyperplanes.
This definition allows a component to meet itself. -/
structure NormalCrossingDivisor (X : AnalyticManifold) where
  support : Set X.space
  closed : IsClosed support
  local_equation : ∀ x : X.space, ∃ e : Chart X, x ∈ e.val.source ∧
    ∃ r : ℕ, ∃ hr : r ≤ X.dimension,
      ∀ y ∈ e.val.source, y ∈ support ↔
        ∃ i : Fin r, e.val y (Fin.castLE hr i) = 0

/-- A labeled adapted chart. Injectivity of branch labels is the additional
simple/strict normal crossing condition, excluding self-intersections. -/
structure AdaptedChart {X : AnalyticManifold} {N : ℕ}
    (D : Fin N → Set X.space) (x : X.space) where
  chart : Chart X
  contains : x ∈ chart.val.source
  branches : ℕ
  branches_le : branches ≤ X.dimension
  label : Fin branches ↪ Fin N
  component_equation : ∀ i : Fin N, ∀ y ∈ chart.val.source,
    y ∈ D i ↔ ∃ a : Fin branches, label a = i ∧
      chart.val y (Fin.castLE branches_le a) = 0

structure SimpleNormalCrossingDivisor (X : AnalyticManifold) where
  count : ℕ
  component : Fin count → Set X.space
  component_closed : ∀ i, IsClosed (component i)
  adapted : ∀ x : X.space, Nonempty (AdaptedChart component x)

def SimpleNormalCrossingDivisor.support {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Set X.space := ⋃ i, D.component i

def SimpleNormalCrossingDivisor.openComplement {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) : Opens X.space :=
  ⟨D.supportᶜ, (isClosed_iUnion_of_finite D.component_closed).isOpen_compl⟩

def SimpleNormalCrossingDivisor.inclusion {X : AnalyticManifold}
    (D : SimpleNormalCrossingDivisor X) :
    TopCat.of D.openComplement ⟶ X.space :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- Each boundary component is also a genuine algebraic closed immersion. -/
structure AlgebraicSNCDivisor (X : SmoothVariety) where
  analytic : SimpleNormalCrossingDivisor X.analytic
  componentScheme : Fin analytic.count → AlgebraicGeometry.Scheme
  immersion : ∀ i, componentScheme i ⟶ X.scheme
  closedImmersion : ∀ i, AlgebraicGeometry.IsClosedImmersion (immersion i)
  smooth : ∀ i, AlgebraicGeometry.Smooth (immersion i ≫ X.toBase)
  points_image : ∀ i (x : X.analytic.space), x ∈ analytic.component i ↔
    ∃ p : ComplexPoint (immersion i ≫ X.toBase),
      p.val ≫ immersion i = (X.points x).val

/-- Definition 4.1. Properness is part of compactification; no MHS conclusion
or filtered comparison theorem is assumed in this input structure. -/
structure GoodCompactification (U : SmoothVariety) where
  ambient : SmoothVariety
  proper : AlgebraicGeometry.IsProper ambient.toBase
  compact : CompactSpace ambient.analytic.space
  divisor : AlgebraicSNCDivisor ambient
  openEmbedding : VarietyMorphism U ambient
  algebraicOpenImmersion : AlgebraicGeometry.IsOpenImmersion openEmbedding.algebraic
  complementEquiv : U.analytic.space ≃ₜ divisor.analytic.openComplement
  inclusion_eq : ∀ x, openEmbedding.analyticMap x = (complementEquiv x).val

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
