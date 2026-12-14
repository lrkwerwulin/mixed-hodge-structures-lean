import CodexAIGCNativeGodementSingleTotalNaturality
import CodexAIGCNativeBoundedGodementSectionsComputation

/-! Prepared, unverified: the canonical actual augmentation from the
original sheaf complex to total Godement, as a genuine natural
transformation. No total augmentation quasi-isomorphism is assumed here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

def nativeGodementTotalAugmentation :
    𝟭 (CochainComplex (ModuleSheaf R X) ℤ) ⟶
      NativeGodement.totalResolutionFunctor R X :=
  (nativeGodementSingleTotalCollapseNatIso R X).inv ≫
    NativeGodement.totalBicomplexAugmentation R X

def nativeBoundedGodementTotalAugmentation :
    𝟭 (CochainComplex.Plus (ModuleSheaf R X)) ⟶
      nativeBoundedGodementTotalFunctor R X where
  app K := ObjectProperty.homMk ((nativeGodementTotalAugmentation R X).app K.obj)
  naturality K L f := by
    apply ObjectProperty.hom_ext
    exact (nativeGodementTotalAugmentation R X).naturality f.hom

lemma nativeGodementTotalAugmentation_component
    (K : CochainComplex (ModuleSheaf R X) ℤ) :
    (nativeGodementTotalAugmentation R X).app K =
      (nativeGodementSingleTotalCollapseIso R X K).inv ≫
        (NativeGodement.totalBicomplexAugmentation R X).app K := rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves
