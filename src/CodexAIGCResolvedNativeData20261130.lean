import CodexAIGCPetersSteenbrinkCh04Sec03Functoriality
import CodexAIGCNativeGodementTotalDirectImageComparison
import CodexAIGCPetersSteenbrinkCh05Sec03NativeLogFaces

/-!
# Actual resolved native data extracted for independent coherence checking

The three definitions below are byte-for-byte source-line copies of the
accepted 2026-11-29 combined increment. Their original declaration names,
actual functors and endpoints are retained. This data split introduces no
coherence statement and no replacement comparison. Do not import it together
with the unsplit increment, which defines the same three names.
See RESOLVED_NATIVE_DATA_SOURCE_MAP.json for the exact source hash and lines.
-/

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

namespace ResolvedDirectImage

variable (R : Type) [CommRing R]

/-- Resolve a specified cross-space chain map.  The middle comparison
has the canonical direction Gtot_T(f_* L) to f_* Gtot_S(L).  No inverse
of that comparison, and no exactness of ordinary pushforward, is used. -/
def pullback {S T : TopCat} (f : S ⟶ T)
    {K : CochainComplex (ModuleSheaf R T) ℤ}
    {L : CochainComplex (ModuleSheaf R S) ℤ}
    (u : K ⟶ directImageComplex R f L) :
    (NativeGodement.totalResolutionFunctor R T).obj K ⟶
      directImageComplex R f ((NativeGodement.totalResolutionFunctor R S).obj L) :=
  (NativeGodement.totalResolutionFunctor R T).map
      (u ≫ (mappedDirectImageIso R f L).inv) ≫
    NativeGodement.DirectImageComparison.totalMap R f L ≫
    (mappedDirectImageIso R f
      ((NativeGodement.totalResolutionFunctor R S).obj L)).hom

end ResolvedDirectImage

namespace LogPairLevel

variable {Y : TopCat} (L : LogPairLevel Y)

/-- The native level of the existing Godement-derived augmentation
pushforward, with its original logarithmic complex as input. -/
def derivedNative : CochainComplex (ModuleSheaf ℂ Y) ℤ :=
  (godementDerivedPushFunctor ℂ L.augmentation).obj
    (logarithmicDeRham L.compactification.divisor.analytic)

end LogPairLevel

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The prescribed derived native coface over Y.  The logarithmic
pullback is resolved on its actual ambient space before either spatial
pushforward is composed with the augmentation. -/
def derivedNativeFace {q r : SemiSimplexCategory} (f : q ⟶ r) :
    (L.level q).derivedNative ⟶ (L.level r).derivedNative :=
  directImageComplexMap ℂ (L.level q).augmentation
      (ResolvedDirectImage.pullback ℂ (G.logFace f).map (logPullbackMap (G.logFace f))) ≫
    (CodexAIGC.DirectImageComposition.complexIso ℂ (G.logFace f).map
      (L.level q).augmentation
        ((NativeGodement.totalResolutionFunctor ℂ
          (L.level r).compactification.ambient.analytic.space).obj
            (logarithmicDeRham (L.level r).compactification.divisor.analytic))).hom ≫
    eqToHom (congrArg
      (fun a => directImageComplex ℂ a
        ((NativeGodement.totalResolutionFunctor ℂ
          (L.level r).compactification.ambient.analytic.space).obj
            (logarithmicDeRham (L.level r).compactification.divisor.analytic)))
      (G.logFace_augmentation f))

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
