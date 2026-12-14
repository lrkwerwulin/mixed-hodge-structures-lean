import CodexAIGCPetersSteenbrinkCh05Sec03LogarithmicPairGeometry
import CodexAIGCPetersSteenbrinkCh05Sec03SingularCohomology
import CodexAIGCPetersSteenbrinkCh05Sec01RealizationAugmentation
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
Peters–Steenbrink V, Definition 5.8: true algebraic
semi-simplicial resolution geometry and actual analytic augmentation.
The derived Godement descent specification is in a separate module
to make Lean memory/compilation requirements manageable.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

/-- Honest algebraic closed subvariety of a finite-type C-scheme. -/
structure AlgebraicResolutionPair (X : ComplexVariety)
    (AX : Analytification X) where
  D : ComplexVariety
  AD : Analytification D
  inclusion : D.scheme ⟶ X.scheme
  over : inclusion ≫ X.toBase = D.toBase
  closed : AlgebraicGeometry.IsClosedImmersion inclusion
  analyticInclusion : AD.space ⟶ AX.space
  points : ∀ x : AD.space,
    (AX.pointEquiv (analyticInclusion x)).val =
      (AD.pointEquiv x).val ≫ inclusion

/-- The literal set of analytic points of the algebraic closed
subvariety, not an unrelated chosen support subset. -/
def AlgebraicResolutionPair.support {X : ComplexVariety}
    {AX : Analytification X} (P : AlgebraicResolutionPair X AX) :
    Set AX.space := Set.range P.analyticInclusion

/-- A genuine semisimplicial realization of a diagram of
logarithmic pairs, including algebraic and analytic comparison
of face maps. -/
structure SemisimplicialResolutionGeometry
    (X : ComplexVariety) (AX : Analytification X)
    (P : AlgebraicResolutionPair X AX) where
  diagram : CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.SemisimplicialLogarithmicPairs
  spaces : SemiSimplexCategoryᵒᵖ ⥤ TopCat
  spaceIso : ∀ q : SemiSimplexCategory,
    spaces.obj (op q) ≅ (diagram.level q).ambient.analytic.space
  facesAgree : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    spaces.map f.op ≫ (spaceIso q).hom =
      (spaceIso r).hom ≫ (diagram.face f).map.analyticMap
  εScheme : ∀ q : SemiSimplexCategory,
    (diagram.level q).ambient.scheme ⟶ X.scheme
  εOver : ∀ q : SemiSimplexCategory,
    εScheme q ≫ X.toBase = (diagram.level q).ambient.toBase
  εAnalytic : ∀ q : SemiSimplexCategory,
    (diagram.level q).ambient.analytic.space ⟶ AX.space
  εPoints : ∀ (q : SemiSimplexCategory)
    (x : (diagram.level q).ambient.analytic.space),
    (AX.pointEquiv (εAnalytic q x)).val =
      ((diagram.level q).ambient.points x).val ≫ εScheme q
  εFacesScheme : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    (diagram.face f).map.algebraic ≫ εScheme q = εScheme r
  εFacesAnalytic : ∀ {q r : SemiSimplexCategory} (f : q ⟶ r),
    (diagram.face f).map.analyticMap ≫ εAnalytic q = εAnalytic r
  proper : ∀ q : SemiSimplexCategory,
    AlgebraicGeometry.IsProper (εScheme q)
  inverseBoundary : ∀ (q : SemiSimplexCategory)
    (x : (diagram.level q).ambient.analytic.space),
    εAnalytic q x ∈ P.support ↔
      x ∈ (diagram.level q).boundarySupport

/-- The actual levelwise analytic semisimplicial augmentation
associated to the geometric pair-resolution data. -/
def SemisimplicialResolutionGeometry.augmentation
    {X : ComplexVariety} {AX : Analytification X}
    {P : AlgebraicResolutionPair X AX}
    (G : SemisimplicialResolutionGeometry X AX P) :
    SemiSimplicialAugmentation G.spaces AX.space where
  ε q := (G.spaceIso q).hom ≫ G.εAnalytic q
  naturality := by
    intro q r f
    rw [← Category.assoc, G.facesAgree, Category.assoc, G.εFacesAnalytic]

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec01
