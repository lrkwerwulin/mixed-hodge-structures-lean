import CodexAIGCNativeRestrictionGodementQuotient
import CodexAIGCNativeGodementResolutionComplex

/-! Actual: the actual restriction/Godement quotient comparison
iterates naturally; actual quotient projections and augmentations commute. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictGodementIterNatIso : (n : ℕ) →
    quotientIterFunctor S X n ⋙ restrict X f ≅ restrict X f ⋙ quotientIterFunctor R X n
  | 0 => NatIso.ofComponents (fun _ => Iso.refl _) (by intro A B g; rfl)
  | n+1 => Functor.isoWhiskerLeft (quotientIterFunctor S X n)
      (restrictGodementQuotientNatIso X f) ≪≫
    Functor.isoWhiskerRight (restrictGodementIterNatIso n) (quotientFunctor R X)

def restrictGodementTermNatIso (n : ℕ) :
    degreeFunctor S X n ⋙ restrict X f ≅ restrict X f ⋙ degreeFunctor R X n :=
  Functor.isoWhiskerLeft (quotientIterFunctor S X n)
      (restrictGodementDegreeZeroNatIso X f) ≪≫
    Functor.isoWhiskerRight (restrictGodementIterNatIso X f n) (degreeZeroFunctor R X)

lemma restrictGodementIter_projection (A : ModuleSheaf S X) (n : ℕ) :
    (restrict X f).map ((quotientProjection S X).app ((quotientIterFunctor S X n).obj A)) ≫
      (restrictGodementIterNatIso X f (n+1)).hom.app A =
    (restrictGodementTermNatIso X f n).hom.app A ≫
      (quotientProjection R X).app ((quotientIterFunctor R X n).obj ((restrict X f).obj A)) := by
  change _ ≫ ((restrictGodementQuotientIso X f _).hom ≫
      (quotientFunctor R X).map ((restrictGodementIterNatIso X f n).hom.app A)) =
    ((restrictGodementDegreeZeroIso X f _).hom ≫
      (degreeZeroFunctor R X).map ((restrictGodementIterNatIso X f n).hom.app A)) ≫ _
  rw [← Category.assoc, restrictGodementQuotientIso_projection, Category.assoc]
  rw [← (quotientProjection R X).naturality]
  simp only [Category.assoc]
  rfl

lemma restrictGodementIter_augmentation (A : ModuleSheaf S X) (n : ℕ) :
    (restrict X f).map ((augmentation S X).app ((quotientIterFunctor S X n).obj A)) ≫
      (restrictGodementTermNatIso X f n).hom.app A =
    (restrictGodementIterNatIso X f n).hom.app A ≫
      (augmentation R X).app ((quotientIterFunctor R X n).obj ((restrict X f).obj A)) := by
  change _ ≫ ((restrictGodementDegreeZeroIso X f _).hom ≫
      (degreeZeroFunctor R X).map ((restrictGodementIterNatIso X f n).hom.app A)) = _
  rw [← Category.assoc, restrictGodementDegreeZeroIso_augmentation]
  exact ((augmentation R X).naturality ((restrictGodementIterNatIso X f n).hom.app A)).symm

end CodexAIGC.MixedHodge.NativeSheafCoefficients