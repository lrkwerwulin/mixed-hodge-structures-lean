import CodexAIGCNativeGodementFamilyDegreeZeroIso
import CodexAIGCNativeGodementPointwiseProductEpis
import CodexAIGCNativeGodementSkyscraperExactness

/-! Actual: actual product-skyscraper families preserve epimorphisms
using the actual sectionwise epimorphisms of their skyscraper components
and exact products of modules. Their right-adjoint kernels then give
preservation of homology. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] Classical.propDecidable
open CategoryTheory Limits TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma familySkyscraper_map_product_square {A B : ModuleFamily R X} (f : A ⟶ B) :
    (familySkyscraperFunctor R X).map f ≫ (piObjIso (familyPointFunctor R X) B).hom =
      (piObjIso (familyPointFunctor R X) A).hom ≫
        Limits.Pi.map (fun x => (familyPointFunctor R X x).map f) := by
  apply Pi.hom_ext
  intro x
  simp only [Category.assoc,piObjIso_hom_comp_π,Limits.Pi.map_π]
  simp only [piObjIso_hom_comp_π_assoc]
  exact (Pi.π (familyPointFunctor R X) x).naturality f

instance familySkyscraper_preservesEpimorphisms :
    (familySkyscraperFunctor R X).PreservesEpimorphisms where
  preserves {A B} f hf := by
    letI := hf
    let p := fun x => (familyPointFunctor R X x).map f
    have hp (x : X) (U : (Opens X)ᵒᵖ) : Epi ((p x).hom.app U) :=
      skyscraper_map_app_epi R X x (f.app (Discrete.mk x)) U
    haveI : Epi (Limits.Pi.map p) := sheafPiMap_epi_of_pointwise R X p hp
    haveI : Epi ((familySkyscraperFunctor R X).map f ≫
        (piObjIso (familyPointFunctor R X) B).hom) := by
      rw [familySkyscraper_map_product_square]
      infer_instance
    exact (epi_comp_iff_of_isIso ((familySkyscraperFunctor R X).map f)
      (piObjIso (familyPointFunctor R X) B).hom).mp inferInstance

instance familySkyscraper_preservesHomology :
    (familySkyscraperFunctor R X).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

end CodexAIGC.MixedHodge.NativeGodement

