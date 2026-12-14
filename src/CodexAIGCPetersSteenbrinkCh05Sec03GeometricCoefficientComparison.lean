import CodexAIGCAmbientGodementCoefficientSupport20261130
import CodexAIGCPetersSteenbrinkCh05Sec03RationalGeometricFaces
import CodexAIGCScalarDirectImageComplex

/-!
# Coefficient comparison for the specified geometric Godement faces

The coefficient map is the existing normalized change of constants in the
Chapter-IV Godement model, followed by ordinary pushforward to the common
augmentation target. The naturality statement is about these prescribed
maps. IntegerCoefficients and RationalCoefficients retain their original
real-subring presentations.

The rational-to-complex map here ends in the complex-coefficient Godement
model. It is only the coefficient part of the original second comparison;
it does not replace its remaining filtered zigzag by a map to log forms.
No shifted-weight, derived-descent or full mixed-Hodge-complex conclusion
is asserted by this ordinary coefficient diagram.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

open CategoryTheory CategoryTheory.Limits

namespace CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
open CodexAIGC.MixedHodge CodexAIGC.MixedHodge.PetersSteenbrink.Ch04
open NativeModuleSheaves NativeSheafCoefficients

namespace LogPairLevel

variable {Y : TopCat} (L : LogPairLevel Y)

/-- Ordinary pushforward of the existing, normalized Godement coefficient map. -/
def coefficientComparison {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S) :
    L.pushforwardGodement R ⟶ (restrictComplex Y phi).obj (L.pushforwardGodement S) :=
  (L.godementDirectImageIso R).hom ≫
    directImageComplexMap R L.augmentation
      (godementCoefficient L.compactification.divisor.analytic phi) ≫
    (CodexAIGC.ScalarDirectImageComplex.iso phi L.augmentation
      (godementDirectImageConstant S L.compactification.divisor.analytic)).hom ≫
    (restrictComplex Y phi).map (L.godementDirectImageIso S).inv

/-- In the Chapter-IV representation this is exactly its coefficient arrow. -/
theorem coefficientComparison_directImage {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) :
    (L.godementDirectImageIso R).inv ≫ L.coefficientComparison phi ≫
        (restrictComplex Y phi).map (L.godementDirectImageIso S).hom =
      directImageComplexMap R L.augmentation
        (godementCoefficient L.compactification.divisor.analytic phi) ≫
      (CodexAIGC.ScalarDirectImageComplex.iso phi L.augmentation
        (godementDirectImageConstant S L.compactification.divisor.analytic)).hom := by
  let F := restrictComplex Y phi
  let a := directImageComplexMap R L.augmentation
    (godementCoefficient L.compactification.divisor.analytic phi)
  let b := (CodexAIGC.ScalarDirectImageComplex.iso phi L.augmentation
    (godementDirectImageConstant S L.compactification.divisor.analytic)).hom
  have hS : F.map (L.godementDirectImageIso S).inv ≫
      F.map (L.godementDirectImageIso S).hom = 𝟙 _ :=
    (F.mapIso (L.godementDirectImageIso S)).inv_hom_id
  change (L.godementDirectImageIso R).inv ≫
      ((L.godementDirectImageIso R).hom ≫ a ≫ b ≫
        F.map (L.godementDirectImageIso S).inv) ≫
      F.map (L.godementDirectImageIso S).hom = a ≫ b
  calc
    _ = a ≫ b ≫ (F.map (L.godementDirectImageIso S).inv ≫
        F.map (L.godementDirectImageIso S).hom) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = a ≫ b ≫ 𝟙 _ := congrArg (fun f => a ≫ b ≫ f) hS
    _ = a ≫ b := congrArg (fun f => a ≫ f) (Category.comp_id b)

/-- The integer-to-rational coefficient arrow is the actual first comparison
of the original Chapter-IV MHC, after the same ordinary pushforward. -/
theorem coefficientComparison_firstComparison :
    L.coefficientComparison (algebraMap IntegerCoefficients RationalCoefficients) =
      (L.godementDirectImageIso IntegerCoefficients).hom ≫
        directImageComplexMap IntegerCoefficients L.augmentation
          (hodgeDeRhamSheafMHC L.compactification).firstComparison.first.hom ≫
        (CodexAIGC.ScalarDirectImageComplex.iso
          (algebraMap IntegerCoefficients RationalCoefficients) L.augmentation
          (godementDirectImageConstant RationalCoefficients
            L.compactification.divisor.analytic)).hom ≫
        (restrictComplex Y (algebraMap IntegerCoefficients RationalCoefficients)).map
          (L.godementDirectImageIso RationalCoefficients).inv := rfl

end LogPairLevel

namespace GeometricLogFaces

variable {Y : TopCat} {L : SemiSimplicialLogPair Y} (G : GeometricLogFaces L)

/-- The prescribed cross-space Godement faces commute with the prescribed
change of constants. The proof obligation includes the actual stalk-product,
quotient and scalar-restriction comparison maps, not an arbitrary square. -/
theorem coefficientFace_changeCoefficients {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {q r : SemiSimplexCategory} (f : q ⟶ r) :
    G.coefficientFace R f ≫ (L.level r).coefficientComparison phi =
      (L.level q).coefficientComparison phi ≫
        (restrictComplex Y phi).map (G.coefficientFace S f) := by
  let P := G.logFace f
  let a := (L.level q).augmentation
  let b := (L.level r).augmentation
  let h := G.logFace_augmentation f
  let cK := godementCoefficient (L.level q).compactification.divisor.analytic phi
  let cL := godementCoefficient (L.level r).compactification.divisor.analytic phi
  let H := restrictComplex Y phi
  let uR := AugmentedLogPullback.push R P.map a b h (ambientGodementPullback R P)
  let uS := AugmentedLogPullback.push S P.map a b h (ambientGodementPullback S P)
  let dK := CoefficientDirectImage.push phi a cK
  let dL := CoefficientDirectImage.push phi b cL
  let eRq := (L.level q).godementDirectImageIso R
  let eRr := (L.level r).godementDirectImageIso R
  let eSq := (L.level q).godementDirectImageIso S
  let eSr := (L.level r).godementDirectImageIso S
  have hs : uR ≫ dL = dK ≫ H.map uS :=
    CoefficientDirectImage.augmented_square phi P.map a b h
      (ambientGodementPullback R P) (ambientGodementPullback S P) cK cL
      (ambientGodementPullback_changeCoefficients phi P)
  have hc : H.map eSq.inv ≫ H.map eSq.hom = 𝟙 _ := (H.mapIso eSq).inv_hom_id
  have heq : (eRq.hom ≫ uR ≫ eRr.inv) ≫ (eRr.hom ≫ dL ≫ H.map eSr.inv) =
      (eRq.hom ≫ dK ≫ H.map eSq.inv) ≫ H.map (eSq.hom ≫ uS ≫ eSr.inv) := by
    simp only [Functor.map_comp, Category.assoc, reassoc_of% eRr.inv_hom_id,
      reassoc_of% hc, Category.id_comp]
    simpa only [Category.assoc] using congrArg (fun z => eRq.hom ≫ z ≫ H.map eSr.inv) hs
  simpa only [eRq, eRr, eSq, eSr, uR, uS, dK, dL, cK, cL, H, P, a, b, h,
    coefficientFace, LogPairLevel.coefficientComparison, CoefficientDirectImage.push,
    AugmentedLogPullback.push, Functor.map_comp, Category.assoc] using heq

/-- Natural coefficient comparison of the actual semi-cosimplicial complexes. -/
def coefficientComparisonNat {R S : Type} [CommRing R] [CommRing S] (phi : R →+* S) :
    G.coefficientCochains R ⟶ G.coefficientCochains S ⋙ restrictComplex Y phi where
  app q := (L.level q).coefficientComparison phi
  naturality _ _ f := G.coefficientFace_changeCoefficients phi f

@[simp] theorem coefficientComparisonNat_app {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (q : SemiSimplexCategory) :
    (G.coefficientComparisonNat phi).app q = (L.level q).coefficientComparison phi := rfl

/-- The original integer-to-rational first coefficient comparison, levelwise
and natural for the specified geometric source faces. -/
def integralRationalComparison :
    G.coefficientCochains IntegerCoefficients ⟶
      G.coefficientCochains RationalCoefficients ⋙
        restrictComplex Y (algebraMap IntegerCoefficients RationalCoefficients) :=
  G.coefficientComparisonNat (algebraMap IntegerCoefficients RationalCoefficients)

@[simp] theorem integralRationalComparison_app (q : SemiSimplexCategory) :
    G.integralRationalComparison.app q =
      (L.level q).coefficientComparison
        (algebraMap IntegerCoefficients RationalCoefficients) := rfl

/-- Only the coefficient part leading to the complex Godement model. The
remaining de Rham/filtered zigzag is retained as a separate problem. -/
def rationalComplexGodementComparison :
    G.coefficientCochains RationalCoefficients ⟶
      G.coefficientCochains ℂ ⋙ restrictComplex Y (algebraMap RationalCoefficients ℂ) :=
  G.coefficientComparisonNat (algebraMap RationalCoefficients ℂ)

@[simp] theorem rationalComplexGodementComparison_app (q : SemiSimplexCategory) :
    G.rationalComplexGodementComparison.app q =
      (L.level q).coefficientComparison (algebraMap RationalCoefficients ℂ) := rfl

end GeometricLogFaces
end CodexAIGC.MixedHodge.PetersSteenbrink.Ch05.Sec03
