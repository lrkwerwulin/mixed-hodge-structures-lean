import CodexAIGCNativeComplexDerivedGlobalSectionsComputation

/-! Actual complex derived global sections are computed by any genuine
K-injective quasi-isomorphic replacement, using proved derived hom-set dictionaries. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativeReplacementHomotopyIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (f : K.obj ⟶ J) [QuasiIso f] :
    nativePlusInjectiveHomotopyObj R X K ≅
      (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj J := by
  letI : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleSheaf R X) f).mpr inferInstance
  exact nativeKInjectiveHomotopyIsoOfDerivedIso R X
    (nativePlusInjectiveComplex R X K) J
    ((nativePlusReplacementDerivedIso R X K).symm ≪≫
      asIso (DerivedCategory.Q.map f) ≪≫
      ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app J).symm)

def nativeComplexDerivedGlobalSectionsAnyReplacementIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (f : K.obj ⟶ J) [QuasiIso f] :
    (nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj J) :=
  (nativeComplexDerivedGlobalSectionsFactors R X).app K ≪≫
    ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).mapIso
      (nativeReplacementHomotopyIso R X K J f) ≪≫
    ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app J

def nativeHypercohomologyAnyReplacementIso
    (K : CochainComplex.Plus (ModuleSheaf R X))
    (J : CochainComplex (ModuleSheaf R X) ℤ) [J.IsKInjective]
    (f : K.obj ⟶ J) [QuasiIso f] (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj J).homology n :=
  (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).mapIso
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso R X K J f) ≪≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).app
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj J)

end CodexAIGC.MixedHodge.NativeModuleSheaves
