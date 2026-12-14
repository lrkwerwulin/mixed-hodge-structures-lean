import CodexAIGCNativeReplacementComparisonNaturality

/-! Prepared, unverified: arbitrary-replacement computation agrees with
the chosen replacement when the actual chosen augmentation is supplied.
This removes an object-isomorphism ambiguity in the native cone LES. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeReplacementHomotopyIso_self
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    nativeReplacementHomotopyIso R X K (nativePlusInjectiveComplex R X K)
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K)) =
      Iso.refl _ := by
  apply Iso.ext
  apply (CochainComplex.IsKInjective.Qh_map_bijective _
    (nativePlusInjectiveComplex R X K)).injective
  rw [nativeReplacementHomotopyIso_Qh_hom]
  simp only [Iso.refl_hom]
  rw [DerivedCategory.Qh.map_id]
  change (nativePlusReplacementDerivedIso R X K).inv ≫
    (nativePlusReplacementDerivedIso R X K).hom = 𝟙 _
  exact (nativePlusReplacementDerivedIso R X K).inv_hom_id

lemma nativeAnyReplacementIso_self
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    nativeComplexDerivedGlobalSectionsAnyReplacementIso R X K
      (nativePlusInjectiveComplex R X K)
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K)) =
      nativeComplexDerivedGlobalSectionsComputedIso R X K := by
  let G := (nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)
  let I := nativePlusInjectiveComplex R X K
  let S := (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj I
  let e : (nativeComplexDerivedGlobalSections R X).obj
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.obj K) ≅ G.obj S :=
    (nativeComplexDerivedGlobalSectionsFactors R X).app K
  let d : G.obj S ≅ (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj I) :=
    ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).app I
  change e ≪≫ G.mapIso (nativeReplacementHomotopyIso R X K I
    (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K))) ≪≫ d = e ≪≫ d
  rw [nativeReplacementHomotopyIso_self]
  change e ≪≫ G.mapIso (Iso.refl S) ≪≫ d = e ≪≫ d
  rw [G.mapIso_refl, Iso.refl_trans]
end CodexAIGC.MixedHodge.NativeModuleSheaves
