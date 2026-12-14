import CodexAIGCNativeGodementOpenSections
import Mathlib.Topology.Sheaves.Flasque

/-! Genuine restriction surjectivity of the product-of-skyscrapers
Godement object, obtained by lifting each actual stalk coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits TopologicalSpace Opposite
namespace CodexAIGC.MixedHodge.NativeGodement
variable {M : Type} [TopologicalSpace M]

lemma realGodementSectionProductIso_coordinate
    (A : SheafCategory ℝ (TopCat.of M)) (U : Opens M) (x : M) :
    (realGodementSectionProductIso A U).hom ≫
      ModuleCat.ofHom (LinearMap.proj x) =
      ((projection ℝ (TopCat.of M) x).app A).hom.app (op U) := by
  simp only [realGodementSectionProductIso, Iso.trans_hom, Category.assoc]
  rw [ModuleCat.piIsoPi_hom_ker_subtype, PreservesProduct.iso_hom]
  erw [piComparison_comp_π]
  simp only [Functor.mapIso_hom]
  erw [← Functor.map_comp, piObjIso_hom_comp_π]
  rfl

lemma realGodementRestriction_surjective
    (A : SheafCategory ℝ (TopCat.of M)) (U V : Opens M) (h : U ≤ V) :
    Function.Surjective
      (((degreeZeroFunctor ℝ (TopCat.of M)).obj A).obj.map (homOfLE h).op) := by
  classical
  let B := (degreeZeroFunctor ℝ (TopCat.of M)).obj A
  have hp : ∀ x : M, Function.Surjective
      (((pointFunctor ℝ (TopCat.of M) x).obj A).obj.map (homOfLE h).op) := by
    intro x
    letI : TopCat.Sheaf.IsFlasque ((pointFunctor ℝ (TopCat.of M) x).obj A) := by
      change TopCat.Sheaf.IsFlasque (skyscraperSheaf (X := TopCat.of M) x
        (TopCat.Presheaf.stalk A.obj x))
      exact isFlasque_skyscraperSheaf_of_hasZeroObject (X := TopCat.of M) x
        (TopCat.Presheaf.stalk A.obj x)
    exact (ModuleCat.epi_iff_surjective _).1 inferInstance
  intro s
  let su := (realGodementSectionProductIso A U).hom s
  choose t ht using fun x => hp x (su x)
  let v := (realGodementSectionProductIso A V).inv t
  refine ⟨v, ?_⟩
  apply (ModuleCat.mono_iff_injective (realGodementSectionProductIso A U).hom).1
    inferInstance
  funext x
  have hcV := congrArg (fun f => f.hom v)
    (realGodementSectionProductIso_coordinate A V x)
  have hn := congrArg (fun f => f.hom v)
    (((projection ℝ (TopCat.of M) x).app A).hom.naturality (homOfLE h).op)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.proj_apply] at hcV hn
  have hv : (realGodementSectionProductIso A V).hom v = t := by
    change ((realGodementSectionProductIso A V).inv ≫
      (realGodementSectionProductIso A V).hom).hom t = t
    rw [Iso.inv_hom_id]
    rfl
  have hcRU := congrArg (fun f => f.hom (B.obj.map (homOfLE h).op v))
    (realGodementSectionProductIso_coordinate A U x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_ofHom, LinearMap.proj_apply] at hcRU
  rw [hv] at hcV
  exact hcRU.trans (hn.trans (by rw [← hcV]; exact ht x))

theorem realGodement_isFlasque (A : SheafCategory ℝ (TopCat.of M)) :
    TopCat.Sheaf.IsFlasque ((degreeZeroFunctor ℝ (TopCat.of M)).obj A) := by
  constructor
  intro U V i
  apply (ModuleCat.epi_iff_surjective _).2
  exact realGodementRestriction_surjective A V.unop U.unop i.unop.le

end CodexAIGC.MixedHodge.NativeGodement
