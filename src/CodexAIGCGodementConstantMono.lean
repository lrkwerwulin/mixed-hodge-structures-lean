import CodexAIGCPetersSteenbrinkCh04CohomologyComparison

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits
namespace CodexAIGC.GodementConstantMono
open MixedHodge.PetersSteenbrink.Ch04

theorem mono (R : Type) [CommRing R] (T : TopCat) :
    Mono (godementConstantAugmentation R T) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  by_cases hn : n = 0
  · subst n
    dsimp only [godementConstantAugmentation]
    rw [(Classical.choose_spec (exists_godementConstantAugmentation R T)).1]
    letI : Mono ((MixedHodge.NativeGodement.augmentation R T).app (constantSheaf R T)) :=
      MixedHodge.NativeGodement.augmentation_app_mono R T _
    infer_instance
  · exact mono_of_source_iso_zero _
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (constantSheaf R T) n hn).isoZero

end CodexAIGC.GodementConstantMono
