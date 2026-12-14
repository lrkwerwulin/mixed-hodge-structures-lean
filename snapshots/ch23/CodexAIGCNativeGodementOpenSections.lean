import CodexAIGCNativeGodementOpenStalkProduct
import CodexAIGCSmoothModuleGodementPointValues
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-! Native Godement sections are canonically a product of skyscraper
sections. Restricting to points in the open set discards only terminal
factors, and gives the actual product of stalks over that open set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace Opposite
attribute [local instance] Classical.propDecidable
namespace CodexAIGC.MixedHodge.NativeGodement
variable {M : Type} [TopologicalSpace M]

abbrev realPointSection (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) (x : M) :=
  pointSection ℝ (TopCat.of M) A U x

def realOpenEvaluation (U : Opens M) : SheafCategory ℝ (TopCat.of M) ⥤ ModuleCat.{0} ℝ :=
  openEvaluation ℝ (TopCat.of M) U

instance realOpenEvaluation_preservesLimits (U : Opens M) :
    PreservesLimitsOfShape (Discrete M) (realOpenEvaluation U) :=
  openEvaluation_preservesProducts ℝ (TopCat.of M) U

def realGodementSectionProductIso (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    ((degreeZeroFunctor ℝ (TopCat.of M)).obj A).obj.obj (op U) ≅
      ModuleCat.of ℝ (∀ x : M, realPointSection A U x) :=
  sectionProductIso ℝ (TopCat.of M) A U

def realPointSectionCast (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M)
    (x : M) (hx : x ∈ U) :
    realPointSection A U x ≅ TopCat.Presheaf.stalk A.obj x :=
  pointSectionCast ℝ A U x hx

def realGodementActiveCoordinates (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    (∀ x : M, realPointSection A U x) →ₗ[ℝ]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :=
  activeStalkCoordinates ℝ A U

def realGodementFillCoordinates (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M)
    (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M)))
    (x : M) : realPointSection A U x :=
  fillStalkCoordinates ℝ A U s x

lemma realGodementActiveCoordinates_fill (A : SheafCategory ℝ (TopCat.of M))
    (U : Opens M) (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :
    realGodementActiveCoordinates A U (realGodementFillCoordinates A U s) = s :=
  activeStalkCoordinates_fill ℝ A U s

lemma realGodementFillCoordinates_active (A : SheafCategory ℝ (TopCat.of M))
    (U : Opens M) (s : ∀ x : M, realPointSection A U x) :
    realGodementFillCoordinates A U (realGodementActiveCoordinates A U s) = s :=
  fillStalkCoordinates_active ℝ A U s

def realGodementActiveEquiv (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    (∀ x : M, realPointSection A U x) ≃ₗ[ℝ]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :=
  activeStalkEquiv ℝ A U

end CodexAIGC.MixedHodge.NativeGodement
