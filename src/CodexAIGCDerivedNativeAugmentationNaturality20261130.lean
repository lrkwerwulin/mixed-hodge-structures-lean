import CodexAIGCResolvedNativeAugmentationData20261130
import CodexAIGCDirectImageCoherence20261130

/-! Strict augmentation naturality, using the independent direct-image
coherence helpers for the original specified Godement augmentations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge
open CodexAIGC.MixedHodge.NativeModuleSheaves
open CodexAIGC.MixedHodge.PetersSteenbrink.Ch04

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The original native coface and the resolved coface form a strict
square with the specified Godement augmentations.  This proof is
independent of the earlier admitted theorem with the same conclusion. -/
@[reassoc]
theorem nativeToDerived_naturality_proved {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.nativeFace f ≫ (L.level r).nativeToDerived =
      (L.level q).nativeToDerived ≫ G.derivedNativeFace f := by
  have hs := ResolvedDirectImage.pullback_augmentation ℂ
    (G.logFace f).map (logPullbackMap (G.logFace f))
  have hp := DirectImageCoherence.push_square ℂ (G.logFace f).map
    (L.level q).augmentation (L.level r).augmentation
    (G.logFace_augmentation f)
    (logPullbackMap (G.logFace f))
    (ResolvedDirectImage.pullback ℂ (G.logFace f).map
      (logPullbackMap (G.logFace f)))
    ((nativeGodementTotalAugmentation ℂ
      (L.level q).compactification.ambient.analytic.space).app
        (logarithmicDeRham (L.level q).compactification.divisor.analytic))
    ((nativeGodementTotalAugmentation ℂ
      (L.level r).compactification.ambient.analytic.space).app
        (logarithmicDeRham (L.level r).compactification.divisor.analytic)) hs
  have h := congrArg (fun t => (L.level q).nativeDirectImageIso.hom ≫ t) hp
  simpa only [nativeFace, LogPairLevel.nativeToDerived, derivedNativeFace,
    Category.assoc, Iso.inv_hom_id_assoc] using h

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03

#print axioms CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03.GeometricLogFaces.nativeToDerived_naturality_proved
