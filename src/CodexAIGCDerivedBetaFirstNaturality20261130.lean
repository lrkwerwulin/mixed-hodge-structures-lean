import CodexAIGCResolvedGodementCoefficientSquare20261130
import CodexAIGCPetersSteenbrinkCh05DerivedBeta20261129

/-!
# Chain-level naturality of the original first beta arrow

Candidate, not yet compiled. The first arrow is the original
derivedBetaComparison.first.chainMap, identified by its existing anchoring
theorem. Both horizontal expressions retain the specified ambient pullback,
resolution and augmentation maps. The target is the original R-resolution
of the restricted complex coefficient vertex.

This file does not construct filtered horizontal maps, a six-vertex natural
pseudo-morphism, or new coface identity/composition proofs. Naming the original
whole beta object also retains its existing transitive proof obligations.
The preceding all-R square can be checked without that whole-object alias.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge NativeModuleSheaves NativeSheafCoefficients
open PetersSteenbrink.Ch04

/-- The chain map of the existing first beta arrow is natural for the
prescribed all-R resolved ambient maps, with its original target retained. -/
theorem derivedBetaComparison_first_naturality
    {R : Type} [CommRing R] (coeff : R →+* ℂ)
    {U V : SmoothVariety} {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) {B : TopCat}
    (a : C.ambient.analytic.space ⟶ B) (b : E.ambient.analytic.space ⟶ B)
    (h : P.map ≫ a = b) :
    AugmentedLogPullback.push R P.map a b h
        (ResolvedDirectImage.pullback R P.map (ambientGodementPullback R P)) ≫
      (derivedBetaComparison R E.divisor.analytic b coeff).first.chainMap =
    (derivedBetaComparison R C.divisor.analytic a coeff).first.chainMap ≫
      AugmentedLogPullback.push R P.map a b h
        (ResolvedDirectImage.pullback R P.map
          ((restrictComplex C.ambient.analytic.space coeff).map
              (ambientGodementPullback ℂ P) ≫
            (CodexAIGC.ScalarDirectImageComplex.iso coeff P.map
              (godementDirectImageConstant ℂ E.divisor.analytic)).inv)) := by
  simpa only [derivedBetaComparison_first_chainMap] using
    ResolvedGodementCoefficientSquare.pushed coeff P a b h

namespace GeometricLogFaces

/-- Specialization to the original coefficient ring and the actual
geometric face, using the existing level beta object without replacement. -/
theorem derivedBeta_first_naturality
    {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)
    {q r : SemiSimplexCategory} (f : q ⟶ r) :
    AugmentedLogPullback.push RationalCoefficients (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f)
        (ResolvedDirectImage.pullback RationalCoefficients (G.logFace f).map
          (ambientGodementPullback RationalCoefficients (G.logFace f))) ≫
      (L.level r).derivedBeta.first.chainMap =
    (L.level q).derivedBeta.first.chainMap ≫
      AugmentedLogPullback.push RationalCoefficients (G.logFace f).map
        (L.level q).augmentation (L.level r).augmentation
        (G.logFace_augmentation f)
        (ResolvedDirectImage.pullback RationalCoefficients (G.logFace f).map
          ((restrictComplex (L.level q).compactification.ambient.analytic.space
              (algebraMap RationalCoefficients ℂ)).map
                (ambientGodementPullback ℂ (G.logFace f)) ≫
            (CodexAIGC.ScalarDirectImageComplex.iso (algebraMap RationalCoefficients ℂ)
              (G.logFace f).map
              (godementDirectImageConstant ℂ
                (L.level r).compactification.divisor.analytic)).inv)) := by
  simpa only [LogPairLevel.derivedBeta] using
    derivedBetaComparison_first_naturality (algebraMap RationalCoefficients ℂ)
      (G.logFace f) (L.level q).augmentation (L.level r).augmentation
      (G.logFace_augmentation f)

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
