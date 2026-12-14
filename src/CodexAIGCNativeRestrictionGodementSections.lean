import CodexAIGCNativeRestrictionGodementTotalSubobjects
import CodexAIGCNativeRestrictionGlobalSections
import CodexAIGCNativeModuleDerivedGlobalSections

/-! Actual: coefficient restriction commutes with the actual
whole signed Godement sections complex. Only the genuine right-adjoint
restriction/sections dictionaries are used; no scalar-extension/Γ iso is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeSheafCoefficients
open CategoryTheory HomologicalComplex NativeModuleSheaves NativeGodement
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat) (f : R →+* S)

def restrictSectionsComplexNatIso :
    (restrict X f).mapHomologicalComplex (.up ℤ) ⋙
        (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ) ≅
      (nativeGlobalSections S X).mapHomologicalComplex (.up ℤ) ⋙
        (ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ) := by
  letI : (restrict X f ⋙ nativeGlobalSections R X).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_comp _ _
  letI : (nativeGlobalSections S X ⋙ ModuleCat.restrictScalars f).PreservesZeroMorphisms :=
    CategoryTheory.Functor.preservesZeroMorphisms_comp _ _
  exact NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X f) (.up ℤ)

def restrictedGodementSectionsFunctor :
    CochainComplex (ModuleSheaf S X) ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  totalResolutionFunctor S X ⋙
    (nativeGlobalSections S X).mapHomologicalComplex (.up ℤ) ⋙
      (ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)

def godementRestrictedSectionsFunctor :
    CochainComplex (ModuleSheaf S X) ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  (restrict X f).mapHomologicalComplex (.up ℤ) ⋙
    totalResolutionFunctor R X ⋙
      (nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)

def restrictGodementSectionsNatIso :
    restrictedGodementSectionsFunctor X f ≅ godementRestrictedSectionsFunctor X f :=
  (CategoryTheory.Functor.isoWhiskerLeft (totalResolutionFunctor S X)
      (restrictSectionsComplexNatIso X f)).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight (restrictGodementTotalNatIso X f)
      ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ))

lemma restrictGodementSectionsNatIso_naturality
    {K L : CochainComplex (ModuleSheaf S X) ℤ} (g : K ⟶ L) :
    (restrictedGodementSectionsFunctor X f).map g ≫
      (restrictGodementSectionsNatIso X f).hom.app L =
    (restrictGodementSectionsNatIso X f).hom.app K ≫
      (godementRestrictedSectionsFunctor X f).map g :=
  (restrictGodementSectionsNatIso X f).hom.naturality g

end CodexAIGC.MixedHodge.NativeSheafCoefficients