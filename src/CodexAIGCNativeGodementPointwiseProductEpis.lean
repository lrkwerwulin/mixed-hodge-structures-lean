import CodexAIGCNativeGodementProductMapEpimorphisms
import CodexAIGCNativeGodementDegreeZero
import Mathlib.Topology.Sheaves.Limits
import Mathlib.CategoryTheory.Sites.GlobalSections

/-! Actual: a product of native sheaf morphisms that are actually
epic on every open-set section is epic. The hypothesis is stronger than
sheaf epimorphy; no exactness of arbitrary sheaf products is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Opposite TopologicalSpace
namespace CodexAIGC.MixedHodge.NativeGodement
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def openSectionsFunctor (U : (Opens X)ᵒᵖ) : SheafCategory R X ⥤ ModuleCat.{u} R :=
  (CategoryTheory.sheafSections (Opens.grothendieckTopology X)
    (ModuleCat.{u} R)).obj U

instance openSections_preservesLimits (U : (Opens X)ᵒᵖ) {ι : Type u} :
    PreservesLimitsOfShape (Discrete ι) (openSectionsFunctor R X U) := by
  unfold openSectionsFunctor
  letI : PreservesLimitsOfShape (Discrete ι)
      (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) := by infer_instance
  letI : PreservesLimitsOfShape (Discrete ι)
      ((evaluation ((Opens X)ᵒᵖ) (ModuleCat.{u} R)).obj U) := by infer_instance
  exact preservesLimitsOfShape_of_natIso (sheafSectionsNatIsoEvaluation (J := Opens.grothendieckTopology X) (A := ModuleCat.{u} R) (X := U.unop)).symm

theorem sheafPiMap_epi_of_pointwise {ι : Type u}
    {A B : ι → SheafCategory R X} (f : ∀ i, A i ⟶ B i)
    (hf : ∀ i (U : (Opens X)ᵒᵖ), Epi ((f i).hom.app U)) :
    Epi (Limits.Pi.map f) := by
  apply (TopCat.Sheaf.forget (ModuleCat.{u} R) X).epi_of_epi_map
  apply (NatTrans.epi_iff_epi_app _).mpr
  intro U
  let H := openSectionsFunctor R X U
  letI : ∀ i, Epi (H.map (f i)) := fun i => hf i U
  exact mapPiMap_epi_of_components R H f

end CodexAIGC.MixedHodge.NativeGodement

