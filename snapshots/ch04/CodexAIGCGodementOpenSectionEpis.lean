import CodexAIGCNativeGodementDegreeZeroExactness

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.GodementOpenSectionEpis

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  MixedHodge.NativeGodement

variable (R : Type) [CommRing R] {X Y : TopCat}
  {A B : SheafCategory R X}

/-- A map of degree-zero Godement sheaves induced by an epimorphism is
epic on every open set. The product is taken in the original sheaf category. -/
theorem app_epi (f : A ⟶ B) [Epi f] (U : (Opens X)ᵒᵖ) :
    Epi (((degreeZeroFunctor R X).map f).hom.app U) := by
  let F := degreeZeroFunctor R X
  let H := openSectionsFunctor R X U
  let p (x : X) := (pointFunctor R X x).map f
  haveI (x : X) : Epi (H.map (p x)) := by
    let g := (TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map f.hom
    letI : Epi g := inferInstanceAs
      (Epi ((TopCat.Sheaf.forget (ModuleCat R) X ⋙
        TopCat.Presheaf.stalkFunctor (ModuleCat R) x).map f))
    exact skyscraper_map_app_epi R X x g U
  have h : F.map f ≫ (piObjIso (pointFunctor R X) B).hom =
      (piObjIso (pointFunctor R X) A).hom ≫ Limits.Pi.map p := by
    apply Pi.hom_ext
    intro x
    simp only [Category.assoc, piObjIso_hom_comp_π, Limits.Pi.map_π]
    simp only [piObjIso_hom_comp_π_assoc]
    exact (projection R X x).naturality f
  letI : Epi (H.map (Limits.Pi.map p)) := mapPiMap_epi_of_components R H p
  haveI : Epi (H.map (F.map f) ≫ H.map (piObjIso (pointFunctor R X) B).hom) := by
    rw [← H.map_comp, h, H.map_comp]
    infer_instance
  exact (epi_comp_iff_of_isIso (H.map (F.map f))
    (H.map (piObjIso (pointFunctor R X) B).hom)).mp inferInstance

/-- Pushforward of the original degree-zero Godement functor is exact for
every continuous map. Sectionwise epimorphy supplies the right exactness. -/
theorem pushforward_preservesHomology (g : X ⟶ Y) :
    (degreeZeroFunctor R X ⋙ TopCat.Sheaf.pushforward (ModuleCat R) g).PreservesHomology := by
  let F := degreeZeroFunctor R X
  let P := TopCat.Sheaf.pushforward (ModuleCat R) g
  letI : P.IsRightAdjoint :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) g).isRightAdjoint
  letI : PreservesFiniteLimits F := F.preservesFiniteLimits_of_preservesHomology
  letI : (F ⋙ P).PreservesEpimorphisms := {
    preserves f hf := by
      letI := hf
      apply (TopCat.Sheaf.forget (ModuleCat R) Y).epi_of_epi_map
      apply (NatTrans.epi_iff_epi_app _).mpr
      intro U
      exact app_epi R f (op (Opens.comap g.hom U.unop)) }
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

#print axioms app_epi
#print axioms pushforward_preservesHomology

end CodexAIGC.GodementOpenSectionEpis
