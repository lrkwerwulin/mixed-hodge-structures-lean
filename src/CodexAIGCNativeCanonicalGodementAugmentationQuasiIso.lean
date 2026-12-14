import CodexAIGCNativeGodementCanonicalTotalAugmentation
import CodexAIGCNativeGodementTotalAugmentationQuasiIso

/-! Actual: the canonical augmentation from the original
complex is a QI, derived from the actual signed-total/stalk proof and the
genuine collapse isomorphism. Its QI is not an additional input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

instance nativeGodementTotalAugmentation_quasiIso
    (K : CochainComplex (ModuleSheaf R X) ℤ) :
    QuasiIso ((nativeGodementTotalAugmentation R X).app K) := by
  rw [nativeGodementTotalAugmentation_component]
  letI : QuasiIso ((NativeGodement.totalBicomplexAugmentation R X).app K) :=
    NativeGodement.totalBicomplexAugmentation_quasiIso R X K
  infer_instance

instance nativeBoundedGodementTotalAugmentation_quasiIso
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    QuasiIso ((nativeBoundedGodementTotalAugmentation R X).app K).hom := by
  change QuasiIso ((nativeGodementTotalAugmentation R X).app K.obj)
  infer_instance

end CodexAIGC.MixedHodge.NativeModuleSheaves

