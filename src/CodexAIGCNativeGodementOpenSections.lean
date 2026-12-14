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
  ((pointFunctor ℝ (TopCat.of M) x).obj A).obj.obj (op U)

def realOpenEvaluation (U : Opens M) : SheafCategory ℝ (TopCat.of M) ⥤ ModuleCat.{0} ℝ :=
  TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of M) ⋙
    (evaluation (Opens M)ᵒᵖ (ModuleCat.{0} ℝ)).obj (op U)

instance realOpenEvaluation_preservesLimits (U : Opens M) :
    PreservesLimitsOfShape (Discrete M) (realOpenEvaluation U) := by
  dsimp only [realOpenEvaluation]
  letI : PreservesLimitsOfShape (Discrete M)
      (TopCat.Sheaf.forget (ModuleCat.{0} ℝ) (TopCat.of M)) := by infer_instance
  letI : PreservesLimitsOfShape (Discrete M)
      ((evaluation (Opens M)ᵒᵖ (ModuleCat.{0} ℝ)).obj (op U)) := by infer_instance
  infer_instance

def realGodementSectionProductIso (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    ((degreeZeroFunctor ℝ (TopCat.of M)).obj A).obj.obj (op U) ≅
      ModuleCat.of ℝ (∀ x : M, realPointSection A U x) :=
  (realOpenEvaluation U).mapIso (piObjIso (pointFunctor ℝ (TopCat.of M)) A) ≪≫
    PreservesProduct.iso (realOpenEvaluation U)
      (fun x => (pointFunctor ℝ (TopCat.of M) x).obj A) ≪≫
    ModuleCat.piIsoPi (fun x => realPointSection A U x)

def realPointSectionCast (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M)
    (x : M) (hx : x ∈ U) :
    realPointSection A U x ≅ TopCat.Presheaf.stalk A.obj x :=
  eqToIso (if_pos hx)

def realGodementActiveCoordinates (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    (∀ x : M, realPointSection A U x) →ₗ[ℝ]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) where
  toFun s x := (realPointSectionCast A U (x : M) x.property).hom (s x)
  map_add' s t := by funext x; exact map_add _ _ _
  map_smul' r s := by funext x; exact map_smul _ _ _

def realGodementFillCoordinates (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M)
    (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M)))
    (x : M) : realPointSection A U x :=
  if hx : x ∈ U then (realPointSectionCast A U x hx).inv (s ⟨x,hx⟩) else 0

lemma realGodementActiveCoordinates_fill (A : SheafCategory ℝ (TopCat.of M))
    (U : Opens M) (s : ∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :
    realGodementActiveCoordinates A U (realGodementFillCoordinates A U s) = s := by
  funext x
  simp only [realGodementActiveCoordinates, LinearMap.coe_mk, AddHom.coe_mk,
    realGodementFillCoordinates, dif_pos x.property]
  change ((realPointSectionCast A U (x : M) x.property).inv ≫
    (realPointSectionCast A U (x : M) x.property).hom) (s x) = s x
  rw [Iso.inv_hom_id]
  rfl

lemma realGodementFillCoordinates_active (A : SheafCategory ℝ (TopCat.of M))
    (U : Opens M) (s : ∀ x : M, realPointSection A U x) :
    realGodementFillCoordinates A U (realGodementActiveCoordinates A U s) = s := by
  funext x
  by_cases hx : x ∈ U
  · simp only [realGodementFillCoordinates, dif_pos hx]
    change ((realPointSectionCast A U x hx).hom ≫
      (realPointSectionCast A U x hx).inv) (s x) = s x
    rw [Iso.hom_inv_id]
    rfl
  · letI : Subsingleton (realPointSection A U x) :=
      ModuleCat.subsingleton_of_isZero
        (isTerminalSkyscraperSheafObjObjOfNotMem
          (X := TopCat.of M) (p₀ := x)
          (A := TopCat.Presheaf.stalk A.obj x) hx).isZero
    exact Subsingleton.elim _ _

def realGodementActiveEquiv (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) :
    (∀ x : M, realPointSection A U x) ≃ₗ[ℝ]
      (∀ x : U, ↑(TopCat.Presheaf.stalk A.obj (x : M))) :=
  LinearEquiv.ofBijective (realGodementActiveCoordinates A U)
    ⟨fun s t h => by
      simpa only [realGodementFillCoordinates_active] using
        congrArg (realGodementFillCoordinates A U) h,
      fun s => ⟨realGodementFillCoordinates A U s, realGodementActiveCoordinates_fill A U s⟩⟩

end CodexAIGC.MixedHodge.NativeGodement
