import CodexAIGCResolvedDirectImageSquare20261130
import CodexAIGCAmbientGodementCoefficientSupport20261130
import CodexAIGCDirectImageCoherence20261130

/-!
# The actual coefficient-unit square after resolution over the original ring

Candidate, not yet compiled. The ordinary ambient square is a proved input
theorem about the prescribed constant Godement maps, rather than a field
supplied by a caller. Its two sides are resolved over R and then pushed along
the actual augmentations. The first target remains G_R(restrict K_S).

No comparison with restrict(G_S(K_S)) is needed here. No new horizontal map
is chosen: every horizontal expression uses the existing ambient pullback,
ResolvedDirectImage.pullback, and augmentation composition maps.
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

namespace ResolvedGodementCoefficientSquare

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Resolve the actual ambient coefficient-unit square before applying
either augmentation. This uses the original chosen coefficient morphisms. -/
theorem ambient {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    (NativeGodement.totalResolutionFunctor R C.ambient.analytic.space).map
        (godementCoefficient C.divisor.analytic φ) ≫
      ResolvedDirectImage.pullback R P.map
        ((restrictComplex C.ambient.analytic.space φ).map
            (ambientGodementPullback S P) ≫
          (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
            (godementDirectImageConstant S E.divisor.analytic)).inv) =
    ResolvedDirectImage.pullback R P.map (ambientGodementPullback R P) ≫
      directImageComplexMap R P.map
        ((NativeGodement.totalResolutionFunctor R E.ambient.analytic.space).map
          (godementCoefficient E.divisor.analytic φ)) := by
  exact ResolvedDirectImage.pullback_square R P.map
    (ambientGodementPullback R P)
    ((restrictComplex C.ambient.analytic.space φ).map (ambientGodementPullback S P) ≫
      (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
        (godementDirectImageConstant S E.divisor.analytic)).inv)
    (godementCoefficient C.divisor.analytic φ)
    (godementCoefficient E.divisor.analytic φ)
    (ambientGodementPullback_changeCoefficients_inverse φ P)

/-- The prescribed augmentation pushes give the square whose coefficient
arrows are precisely godementDerivedPushFunctor.map of the original maps. -/
theorem pushed {U V : SmoothVariety}
    {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) {B : TopCat}
    (a : C.ambient.analytic.space ⟶ B) (b : E.ambient.analytic.space ⟶ B)
    (h : P.map ≫ a = b) :
    AugmentedLogPullback.push R P.map a b h
        (ResolvedDirectImage.pullback R P.map (ambientGodementPullback R P)) ≫
      (godementDerivedPushFunctor R b).map (godementCoefficient E.divisor.analytic φ) =
    (godementDerivedPushFunctor R a).map (godementCoefficient C.divisor.analytic φ) ≫
      AugmentedLogPullback.push R P.map a b h
        (ResolvedDirectImage.pullback R P.map
          ((restrictComplex C.ambient.analytic.space φ).map
              (ambientGodementPullback S P) ≫
            (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
              (godementDirectImageConstant S E.divisor.analytic)).inv)) := by
  exact DirectImageCoherence.push_square R P.map a b h
    (ResolvedDirectImage.pullback R P.map (ambientGodementPullback R P))
    (ResolvedDirectImage.pullback R P.map
      ((restrictComplex C.ambient.analytic.space φ).map (ambientGodementPullback S P) ≫
        (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
          (godementDirectImageConstant S E.divisor.analytic)).inv))
    ((NativeGodement.totalResolutionFunctor R C.ambient.analytic.space).map
      (godementCoefficient C.divisor.analytic φ))
    ((NativeGodement.totalResolutionFunctor R E.ambient.analytic.space).map
      (godementCoefficient E.divisor.analytic φ))
    (ambient φ P)

end ResolvedGodementCoefficientSquare
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
