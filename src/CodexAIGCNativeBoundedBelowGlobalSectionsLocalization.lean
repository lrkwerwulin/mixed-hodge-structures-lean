import CodexAIGCNativeBoundedBelowResolutionFunctor
import CodexAIGCNativeKInjectiveDerivedHomotopyIso
import Mathlib.CategoryTheory.Localization.Predicate

/-! The constructed complex-level global sections functor inverts actual
quasi-isomorphisms and descends to their genuine localization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeBoundedBelowResolutionFunctor_map_isIso
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) [QuasiIso f.hom] :
    IsIso ((nativeBoundedBelowResolutionFunctor R X).map f) := by
  letI : IsIso (DerivedCategory.Q.map f.hom) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleSheaf R X) _).mpr inferInstance
  let e := (nativePlusReplacementDerivedIso R X K).symm ≪≫
    asIso (DerivedCategory.Q.map f.hom) ≪≫ nativePlusReplacementDerivedIso R X L
  let e' := nativeKInjectiveHomotopyIsoOfDerivedIso R X
    (nativePlusInjectiveComplex R X K) (nativePlusInjectiveComplex R X L) e
  have he : e'.hom = (nativeBoundedBelowResolutionFunctor R X).map f := rfl
  rw [← he]
  infer_instance

lemma nativeBoundedBelowGlobalSectionsFunctor_inverts :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).IsInvertedBy
      (nativeBoundedBelowGlobalSectionsFunctor R X) := by
  intro K L f hf
  letI : QuasiIso f.hom := hf
  letI := nativeBoundedBelowResolutionFunctor_map_isIso R X f
  change IsIso (((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
    ((nativeBoundedBelowResolutionFunctor R X).map f))
  infer_instance

abbrev NativeBoundedBelowSheafDerivedCategory :=
  (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Localization

def nativeComplexDerivedGlobalSections :
    NativeBoundedBelowSheafDerivedCategory R X ⥤
      HomotopyCategory (ModuleCat.{u} R) (.up ℤ) :=
  Localization.lift (nativeBoundedBelowGlobalSectionsFunctor R X)
    (nativeBoundedBelowGlobalSectionsFunctor_inverts R X)
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q

def nativeComplexDerivedGlobalSectionsFactors :
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q ⋙
      nativeComplexDerivedGlobalSections R X ≅
    nativeBoundedBelowGlobalSectionsFunctor R X :=
  Localization.fac (nativeBoundedBelowGlobalSectionsFunctor R X)
    (nativeBoundedBelowGlobalSectionsFunctor_inverts R X)
    (CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q

def nativeHypercohomologyFunctor (n : ℤ) :
    NativeBoundedBelowSheafDerivedCategory R X ⥤ ModuleCat.{u} R :=
  nativeComplexDerivedGlobalSections R X ⋙
    HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n

end CodexAIGC.MixedHodge.NativeModuleSheaves
