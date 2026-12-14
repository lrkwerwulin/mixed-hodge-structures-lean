import CodexAIGCPetersSteenbrinkCh05Sec03EuclideanAnalytification
import CodexAIGCPetersSteenbrinkCh05Sec05RelativeMixedStatements

/-!
# Chapter V: functorial maps on certified Euclidean realizations

An algebraic map over C determines its map on C-valued points. The
continuous realization is not additional freely chosen data. Continuity
is the one geometric statement obligation; the map's formula, uniqueness,
and its comparison with the existing relative-cohomology interface are
specified directly. This provides geometrically qualified inputs to
Theorems 5.33(iii), 5.41 and Proposition 5.46.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open CategoryTheory
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec05

/-- Actual postcomposition of Spec(C)-valued points by an algebraic map. -/
def algebraicComplexPointMap {X Y : ComplexVariety}
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase) :
    ComplexPoint X.toBase → ComplexPoint Y.toBase :=
  fun p => ⟨p.val ≫ f, by rw [Category.assoc, hf, p.property]⟩

/-- The uniquely specified set map between certified analytic spaces. -/
def euclideanUnderlyingMap {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase) :
    A.analytic.space → B.analytic.space :=
  fun x => B.analytic.pointEquiv.symm
    (algebraicComplexPointMap f hf (A.analytic.pointEquiv x))

/-- Algebraic maps are continuous for the regular-function evaluation
atlases. This is a pending geometric prerequisite, not a Hodge theorem. -/
theorem euclideanUnderlyingMap_continuous {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase) :
    Continuous (euclideanUnderlyingMap A B f hf) := by
  sorry

/-- The induced continuous map with its formula fixed by the scheme map. -/
def euclideanMap {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase) :
    A.analytic.space ⟶ B.analytic.space :=
  TopCat.ofHom ⟨euclideanUnderlyingMap A B f hf,
    euclideanUnderlyingMap_continuous A B f hf⟩

/-- Exact point compatibility, with no geometric assertion beyond the formula. -/
theorem euclideanMap_points {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
    (x : A.analytic.space) :
    (B.analytic.pointEquiv (euclideanMap A B f hf x)).val =
      (A.analytic.pointEquiv x).val ≫ f := by
  simp [euclideanMap, euclideanUnderlyingMap, algebraicComplexPointMap]

/-- There cannot be two different compatible analytic maps for the same
scheme map and the same point identifications. -/
theorem euclideanMap_unique {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
    (g : A.analytic.space ⟶ B.analytic.space)
    (hg : ∀ x, (B.analytic.pointEquiv (g x)).val =
      (A.analytic.pointEquiv x).val ≫ f) :
    g = euclideanMap A B f hf := by
  ext x
  apply B.analytic.pointEquiv.injective
  apply Subtype.ext
  exact (hg x).trans (euclideanMap_points A B f hf x).symm

/-- Identity compatibility of the specified realization map. -/
theorem euclideanMap_id {X : ComplexVariety} (A : EuclideanAnalytification X) :
    euclideanMap A A (𝟙 X.scheme) (by simp) = 𝟙 A.analytic.space := by
  symm
  apply euclideanMap_unique
  intro x
  simp

/-- Composition compatibility of the specified realization map. -/
theorem euclideanMap_comp {X Y Z : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (C : EuclideanAnalytification Z)
    (f : X.scheme ⟶ Y.scheme) (g : Y.scheme ⟶ Z.scheme)
    (hf : f ≫ Y.toBase = X.toBase) (hg : g ≫ Z.toBase = Y.toBase) :
    euclideanMap A C (f ≫ g) (by rw [Category.assoc, hg, hf]) =
      euclideanMap A B f hf ≫ euclideanMap B C g hg := by
  symm
  apply euclideanMap_unique
  intro x
  change (C.analytic.pointEquiv
    (euclideanMap B C g hg (euclideanMap A B f hf x))).val = _
  rw [euclideanMap_points, euclideanMap_points, Category.assoc]

/-- Adapter to the actual mapping-cone relative cohomology API.
The map is determined, not a second analytic-map input. -/
def euclideanAlgebraicAnalyticMap {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase) :
    AlgebraicAnalyticMap X Y A.analytic B.analytic where
  algebraic := f
  over := hf
  analytic := euclideanMap A B f hf
  compatiblePoints := euclideanMap_points A B f hf

/-- Proper scheme maps have proper underlying maps of certified
Euclidean spaces; this is not true for arbitrary point topologies. -/
theorem proper_euclideanMap {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
    [AlgebraicGeometry.IsProper f] :
    IsProperMap (euclideanMap A B f hf) := by
  sorry

/-- A closed immersion is realized as a closed topological embedding. -/
theorem closedImmersion_euclideanMap {X Y : ComplexVariety}
    (A : EuclideanAnalytification X) (B : EuclideanAnalytification Y)
    (f : X.scheme ⟶ Y.scheme) (hf : f ≫ Y.toBase = X.toBase)
    [AlgebraicGeometry.IsClosedImmersion f] :
    Topology.IsClosedEmbedding (euclideanMap A B f hf) := by
  sorry

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
