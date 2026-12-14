import CodexAIGCNativeGodementResolutionComplex
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.Topology.Sheaves.Flasque

/-! Flasqueness of the native Godement resolution over a ring.
Restriction maps of the product lift by the corresponding skyscraper
restriction in each stalk coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace CodexAIGC.MixedHodge.NativeGodement

universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

abbrev pointSection (A : SheafCategory R X) (U : Opens X) (x : X) :=
  ((pointFunctor R X x).obj A).obj.obj (op U)

def openEvaluation (U : Opens X) : SheafCategory R X ⥤ ModuleCat.{u} R :=
  TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙
    (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op U)

instance openEvaluation_preservesProducts (U : Opens X) :
    PreservesLimitsOfShape (Discrete X) (openEvaluation R X U) := by
  dsimp only [openEvaluation]
  letI : PreservesLimitsOfShape (Discrete X) (TopCat.Sheaf.forget (ModuleCat.{u} R) X) :=
    inferInstance
  letI : PreservesLimitsOfShape (Discrete X)
      ((evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op U)) := inferInstance
  infer_instance

/-- Sections of the degree-zero Godement sheaf form the product of the
actual skyscraper sections over the given open. -/
def sectionProductIso (A : SheafCategory R X) (U : Opens X) :
    ((degreeZeroFunctor R X).obj A).obj.obj (op U) ≅
      ModuleCat.of R (∀ x : X, pointSection R X A U x) :=
  (openEvaluation R X U).mapIso (piObjIso (pointFunctor R X) A) ≪≫
    PreservesProduct.iso (openEvaluation R X U) (fun x => (pointFunctor R X x).obj A) ≪≫
    ModuleCat.piIsoPi (fun x => pointSection R X A U x)

lemma sectionProductIso_coordinate (A : SheafCategory R X) (U : Opens X) (x : X) :
    (sectionProductIso R X A U).hom ≫ ModuleCat.ofHom (LinearMap.proj x) =
      ((projection R X x).app A).hom.app (op U) := by
  simp only [sectionProductIso, Iso.trans_hom, Category.assoc]
  rw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom]
  erw [piComparison_comp_π]
  simp only [Functor.mapIso_hom]
  erw [← Functor.map_comp, piObjIso_hom_comp_π]
  rfl

theorem degreeZeroFunctor_isFlasque (A : SheafCategory R X) :
    TopCat.Sheaf.IsFlasque ((degreeZeroFunctor R X).obj A) := by
  classical
  constructor
  intro U V f
  let B := (degreeZeroFunctor R X).obj A
  let eU := sectionProductIso R X A U.unop
  let eV := sectionProductIso R X A V.unop
  change Epi (B.obj.map f)
  apply (ModuleCat.epi_iff_surjective _).2
  intro s
  have hp (x : X) : Function.Surjective
      (((pointFunctor R X x).obj A).obj.map f) := by
    letI : TopCat.Sheaf.IsFlasque ((pointFunctor R X x).obj A) :=
      isFlasque_skyscraperSheaf_of_hasZeroObject (X := X) x
        (TopCat.Presheaf.stalk A.obj x)
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  choose t ht using fun x => hp x ((eV.hom s) x)
  let v := eU.inv t
  have hv : eU.hom v = t := by
    change (eU.inv ≫ eU.hom).hom t = t
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨v, ?_⟩
  apply (ModuleCat.mono_iff_injective eV.hom).1 inferInstance
  funext x
  have hU := congrArg (fun m => m.hom v) (sectionProductIso_coordinate R X A U.unop x)
  have hV' := congrArg (fun m => m.hom (B.obj.map f v))
    (sectionProductIso_coordinate R X A V.unop x)
  have hn := congrArg (fun m => m.hom v) (((projection R X x).app A).hom.naturality f)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.proj_apply] at hU hV' hn
  change (eU.hom v) x = _ at hU
  rw [hv] at hU
  exact hV'.trans (hn.trans (by rw [← hU]; exact ht x))

/-- Every term of the actual native Godement resolution is flasque. -/
theorem resolutionFunctor_X_isFlasque (A : SheafCategory R X) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (((resolutionFunctor R X).obj A).X n) :=
  degreeZeroFunctor_isFlasque R X ((quotientIterFunctor R X n).obj A)

end CodexAIGC.MixedHodge.NativeGodement
