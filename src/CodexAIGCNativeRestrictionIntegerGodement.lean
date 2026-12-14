import CodexAIGCNativeRestrictionGodementResolutionAugmentation
import CodexAIGCNativeComplexFunctorExtendNaturality
import CodexAIGCNativeGodementIntegerTotal

/-! Actual: actual coefficient restriction and the integer
Godement resolution commute naturally, using the frozen genuine generic
zero-extension comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictIntegerGodementNatIso :
    integerResolutionFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      restrict X f ⋙ integerResolutionFunctor R X := by
  let e : integerResolutionFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      (resolutionFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℕ)) ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X) :=
    NatIso.ofComponents
      (fun A => nativeFunctorMapComplexExtendIso (restrict X f)
        ((resolutionFunctor S X).obj A) ComplexShape.embeddingUpNat)
      (fun g => nativeFunctorMapComplexExtendIso_naturality (restrict X f)
        ComplexShape.embeddingUpNat ((resolutionFunctor S X).map g))
  exact e ≪≫ Functor.isoWhiskerRight (restrictGodementResolutionNatIso X f)
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X))

def restrictIntegerSingleNatIso :
    integerSingleFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      restrict X f ⋙ integerSingleFunctor R X := by
  let e : integerSingleFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      (CochainComplex.single₀ (ModuleSheaf S X) ⋙
        (restrict X f).mapHomologicalComplex (.up ℕ)) ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X) :=
    NatIso.ofComponents
      (fun A => nativeFunctorMapComplexExtendIso (restrict X f)
        ((CochainComplex.single₀ (ModuleSheaf S X)).obj A) ComplexShape.embeddingUpNat)
      (fun g => nativeFunctorMapComplexExtendIso_naturality (restrict X f)
        ComplexShape.embeddingUpNat ((CochainComplex.single₀ (ModuleSheaf S X)).map g))
  exact e ≪≫ Functor.isoWhiskerRight (restrictNatSingleIso X f)
    (ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X))

lemma restrictIntegerGodementNatIso_augmentation (A : ModuleSheaf S X) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).map
        ((integerResolutionAugmentation S X).app A) ≫
      (restrictIntegerGodementNatIso X f).hom.app A =
    (restrictIntegerSingleNatIso X f).hom.app A ≫
      (integerResolutionAugmentation R X).app ((restrict X f).obj A) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleSheaf R X)
  have hn := nativeFunctorMapComplexExtendIso_naturality (restrict X f)
    ComplexShape.embeddingUpNat (resolutionAugmentation S X A)
  have ha := congrArg E.map (restrictGodementResolutionIso_augmentation X f A)
  simp only [Functor.map_comp] at ha
  change ((restrict X f).mapHomologicalComplex (.up ℤ)).map
      (HomologicalComplex.extendMap (resolutionAugmentation S X A)
        ComplexShape.embeddingUpNat) ≫
      ((nativeFunctorMapComplexExtendIso (restrict X f)
        ((resolutionFunctor S X).obj A) ComplexShape.embeddingUpNat).hom ≫
        E.map (restrictGodementResolutionIso X f A).hom) =
    ((nativeFunctorMapComplexExtendIso (restrict X f)
      ((CochainComplex.single₀ (ModuleSheaf S X)).obj A)
        ComplexShape.embeddingUpNat).hom ≫
      E.map ((restrictNatSingleIso X f).hom.app A)) ≫
        E.map (resolutionAugmentation R X ((restrict X f).obj A))
  rw [← Category.assoc, hn, Category.assoc]
  have hh := congrArg
    (fun a => (nativeFunctorMapComplexExtendIso (restrict X f)
      ((CochainComplex.single₀ (ModuleSheaf S X)).obj A)
        ComplexShape.embeddingUpNat).hom ≫ a) ha
  convert hh using 1 <;> rfl

end CodexAIGC.MixedHodge.NativeSheafCoefficients