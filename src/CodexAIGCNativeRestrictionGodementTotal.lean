import CodexAIGCNativeRestrictionTotalNaturality
import Mathlib.Algebra.Homology.Additive

/-! Actual: the actual Godement integer bicomplex and signed
whole total commute with coefficient restriction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

local instance (priority := 10000) restrictionTotalExists
    {A : Type} [CommRing A]
    (B : HomologicalComplex₂ (ModuleSheaf A X) (.up ℤ) (.up ℤ)) :
    B.HasTotal (.up ℤ) := integerBicomplex_hasTotal A X B

def restrictGodementBicomplexNatIso :
    integerBicomplexFunctor S X ⋙
        (((restrict X f).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex (.up ℤ)) ≅
      (restrict X f).mapHomologicalComplex (.up ℤ) ⋙ integerBicomplexFunctor R X := by
  letI : (integerResolutionFunctor R X).PreservesZeroMorphisms := inferInstance
  letI : (restrict X f).PreservesZeroMorphisms := inferInstance
  letI : (restrict X f ⋙ integerResolutionFunctor R X).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_comp _ _
  exact NatIso.mapHomologicalComplex (restrictIntegerGodementNatIso X f) (.up ℤ)

def restrictionTotalNatIso :
    HomologicalComplex₂.totalFunctor (ModuleSheaf S X) (.up ℤ) (.up ℤ) (.up ℤ) ⋙
        (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      (((restrict X f).mapHomologicalComplex (.up ℤ)).mapHomologicalComplex (.up ℤ)) ⋙
        HomologicalComplex₂.totalFunctor (ModuleSheaf R X) (.up ℤ) (.up ℤ) (.up ℤ) :=
  NatIso.ofComponents (fun B => restrictTotalComplexIso X f B)
    (fun g => restrictTotalComplexIso_naturality X f g)

def restrictGodementTotalNatIso :
    totalResolutionFunctor S X ⋙ (restrict X f).mapHomologicalComplex (.up ℤ) ≅
      (restrict X f).mapHomologicalComplex (.up ℤ) ⋙ totalResolutionFunctor R X := by
  let T := HomologicalComplex₂.totalFunctor (ModuleSheaf R X)
    (.up ℤ) (.up ℤ) (.up ℤ)
  exact CategoryTheory.Functor.isoWhiskerLeft (integerBicomplexFunctor S X) (restrictionTotalNatIso X f) ≪≫
    CategoryTheory.Functor.isoWhiskerRight (restrictGodementBicomplexNatIso X f) T

def restrictGodementTotalIso (K : CochainComplex (ModuleSheaf S X) ℤ) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).obj
      ((totalResolutionFunctor S X).obj K) ≅
    (totalResolutionFunctor R X).obj
      (((restrict X f).mapHomologicalComplex (.up ℤ)).obj K) :=
  (restrictGodementTotalNatIso X f).app K

lemma restrictGodementTotalIso_naturality
    {K L : CochainComplex (ModuleSheaf S X) ℤ} (g : K ⟶ L) :
    ((restrict X f).mapHomologicalComplex (.up ℤ)).map
        ((totalResolutionFunctor S X).map g) ≫
      (restrictGodementTotalIso X f L).hom =
    (restrictGodementTotalIso X f K).hom ≫
      (totalResolutionFunctor R X).map
        (((restrict X f).mapHomologicalComplex (.up ℤ)).map g) :=
  (restrictGodementTotalNatIso X f).hom.naturality g

end CodexAIGC.MixedHodge.NativeSheafCoefficients