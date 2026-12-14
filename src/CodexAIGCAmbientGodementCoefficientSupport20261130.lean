import CodexAIGCConstantGodementCoefficientExtension20261130
import CodexAIGCCoefficientDirectImageSquare20261130

/-!
# Actual ambient and augmented constant-coefficient squares

Candidate. The ambient equality is proved on the original constant Godement
maps before applying the augmentation. The final theorem uses that equality
to replace the old ordinary coefficient-face naturality proof; it does not
use that old theorem, the old coface laws, or a derived naturality assertion.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 300000

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open NativeModuleSheaves NativeSheafCoefficients NativeSheafFilteredComplexData
open PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)

/-- Scalar change commutes with the actual ambient open-complement
Godement pullback, before the augmentation is applied. -/
theorem ambientGodementPullback_changeCoefficients
    {U V : SmoothVariety} {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    ambientGodementPullback R P ≫
        directImageComplexMap R P.map (godementCoefficient E.divisor.analytic φ) ≫
          (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
            (godementDirectImageConstant S E.divisor.analytic)).hom =
      godementCoefficient C.divisor.analytic φ ≫
        (restrictComplex C.ambient.analytic.space φ).map (ambientGodementPullback S P) := by
  rw [godementCoefficient_eq_constructed φ C.divisor.analytic,
    godementCoefficient_eq_constructed φ E.divisor.analytic]
  exact CoefficientDirectImage.transportPullback_square φ P.openMap
    C.divisor.analytic.inclusion E.divisor.analytic.inclusion P.map (logOpenSquare P)
    (constantGodementPullback R P.openMap) (constantGodementPullback S P.openMap)
    (constantGodementCoefficientExtended φ (TopCat.of C.divisor.analytic.openComplement))
    (constantGodementCoefficientExtended φ (TopCat.of E.divisor.analytic.openComplement))
    (constantGodementPullback_changeCoefficients φ P.openMap)

/-- The same actual ambient square in the inverse scalar-comparison
direction used by the derived coefficient comparison. -/
theorem ambientGodementPullback_changeCoefficients_inverse
    {U V : SmoothVariety} {C : GoodCompactification U} {E : GoodCompactification V}
    (P : CompactLogPairMap C E) :
    godementCoefficient C.divisor.analytic φ ≫
        ((restrictComplex C.ambient.analytic.space φ).map (ambientGodementPullback S P) ≫
          (CodexAIGC.ScalarDirectImageComplex.iso φ P.map
            (godementDirectImageConstant S E.divisor.analytic)).inv) =
      ambientGodementPullback R P ≫
        directImageComplexMap R P.map (godementCoefficient E.divisor.analytic φ) := by
  let H := restrictComplex C.ambient.analytic.space φ
  let e := CodexAIGC.ScalarDirectImageComplex.iso φ P.map
    (godementDirectImageConstant S E.divisor.analytic)
  have h := ambientGodementPullback_changeCoefficients φ P
  calc
    _ = (godementCoefficient C.divisor.analytic φ ≫ H.map (ambientGodementPullback S P)) ≫
        e.inv := (Category.assoc _ _ _).symm
    _ = (ambientGodementPullback R P ≫
        directImageComplexMap R P.map (godementCoefficient E.divisor.analytic φ) ≫ e.hom) ≫
          e.inv := congrArg (fun z => z ≫ e.inv) h.symm
    _ = _ := by simp only [Category.assoc, e.hom_inv_id, Category.comp_id]

namespace CoefficientDirectImage

/-- A proved ordinary coefficient square remains a square after the
specified augmentation push and the actual endpoint equality transport. -/
theorem augmented_square {X Y B : TopCat.{0}}
    (f : X ⟶ Y) (a : Y ⟶ B) (b : X ⟶ B) (h : f ≫ a = b)
    {KR : Complex R Y} {KS : Complex S Y}
    {LR : Complex R X} {LS : Complex S X}
    (uR : KR ⟶ directImageComplex R f LR)
    (uS : KS ⟶ directImageComplex S f LS)
    (cK : KR ⟶ (restrictComplex Y φ).obj KS)
    (cL : LR ⟶ (restrictComplex X φ).obj LS)
    (hs : uR ≫ push φ f cL = cK ≫ (restrictComplex Y φ).map uS) :
    AugmentedLogPullback.push R f a b h uR ≫ push φ b cL =
      push φ a cK ≫
        (restrictComplex B φ).map (AugmentedLogPullback.push S f a b h uS) := by
  cases h
  let H := restrictComplex B φ
  let AR := directImageComplexMap R a uR
  let AS := directImageComplexMap S a uS
  let iR := CodexAIGC.DirectImageComposition.complexIso R f a LR
  let iS := CodexAIGC.DirectImageComposition.complexIso S f a LS
  have hi : iR.hom ≫ push φ (f ≫ a) cL = push φ a (push φ f cL) ≫ H.map iS.hom :=
    (composition_hom φ f a cL).symm
  have hm : AR ≫ push φ a (push φ f cL) = push φ a cK ≫ H.map AS :=
    map_square φ a uR uS cK (push φ f cL) hs
  simp only [AugmentedLogPullback.push, eqToHom_refl, Category.comp_id]
  change (AR ≫ iR.hom) ≫ push φ (f ≫ a) cL = push φ a cK ≫ H.map (AS ≫ iS.hom)
  calc
    _ = AR ≫ (iR.hom ≫ push φ (f ≫ a) cL) := Category.assoc _ _ _
    _ = AR ≫ (push φ a (push φ f cL) ≫ H.map iS.hom) := congrArg (fun z => AR ≫ z) hi
    _ = (AR ≫ push φ a (push φ f cL)) ≫ H.map iS.hom := (Category.assoc _ _ _).symm
    _ = (push φ a cK ≫ H.map AS) ≫ H.map iS.hom := congrArg (fun z => z ≫ H.map iS.hom) hm
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

end CoefficientDirectImage

end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
