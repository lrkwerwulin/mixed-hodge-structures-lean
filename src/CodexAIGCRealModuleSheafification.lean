import Mathlib.Data.Real.Basic
import CodexAIGCNativeModuleSheafResolutions
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! Actual filtered-colimit preservation for real module categories at any
module universe, using the proved native colimit construction. This supplies
native sheafification for real-valued sheaves on arbitrary-universe spaces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u

instance realModuleForget₂_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u,u}
      (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u}) where
  preserves_filtered_colimits _ _ _ :=
    { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone
          (ModuleCat.FilteredColimits.colimitCoconeIsColimit F)
          (AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit
            (F ⋙ forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u})) }

instance realModuleForget_preservesFilteredColimits :
    PreservesFilteredColimitsOfSize.{u,u} (forget (ModuleCat.{u} ℝ)) :=
  Limits.comp_preservesFilteredColimits
    (forget₂ (ModuleCat.{u} ℝ) AddCommGrpCat.{u}) (forget AddCommGrpCat.{u})

instance nativeRealHasSheafify (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{u} ℝ) :=
  inferInstance

instance nativeRealForget_preservesSheafification (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).PreservesSheafification (forget (ModuleCat.{u} ℝ)) :=
  inferInstance

end CodexAIGC.MixedHodge.NativeModuleSheaves
