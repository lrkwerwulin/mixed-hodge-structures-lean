import CodexAIGCNativeComplexDerivedReplacementDictionary

/-! A genuine functor on bounded-below complexes, with maps obtained from
proved K-injective hom-set bijections in the actual derived category. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativePlusLowerBound (K : CochainComplex.Plus (ModuleSheaf R X)) : ℤ :=
  Classical.choose K.property

instance nativePlusLowerBound_isStrictlyGE
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    K.obj.IsStrictlyGE (nativePlusLowerBound R X K) :=
  Classical.choose_spec K.property

abbrev nativePlusInjectiveComplex (K : CochainComplex.Plus (ModuleSheaf R X)) :=
  nativeComplexInjectiveReplacement R X K.obj (nativePlusLowerBound R X K)

abbrev nativePlusInjectiveHomotopyObj (K : CochainComplex.Plus (ModuleSheaf R X)) :=
  (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj
    (nativePlusInjectiveComplex R X K)

abbrev nativePlusReplacementDerivedIso (K : CochainComplex.Plus (ModuleSheaf R X)) :=
  nativeComplexReplacementDerivedIso R X K.obj (nativePlusLowerBound R X K)

def nativePlusInjectiveHomotopyMap
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    nativePlusInjectiveHomotopyObj R X K ⟶ nativePlusInjectiveHomotopyObj R X L :=
  (nativeKInjectiveHomEquiv R X
    (nativePlusInjectiveComplex R X K) (nativePlusInjectiveComplex R X L)).symm
      ((nativePlusReplacementDerivedIso R X K).inv ≫ DerivedCategory.Q.map f.hom ≫
        (nativePlusReplacementDerivedIso R X L).hom)

@[simp] lemma nativePlusInjectiveHomotopyMap_Qh
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    DerivedCategory.Qh.map (nativePlusInjectiveHomotopyMap R X f) =
      (nativePlusReplacementDerivedIso R X K).inv ≫ DerivedCategory.Q.map f.hom ≫
        (nativePlusReplacementDerivedIso R X L).hom :=
  nativeKInjectiveHomEquiv_symm_map R X _ _ _

lemma nativePlusInjectiveHomotopyMap_id
    (K : CochainComplex.Plus (ModuleSheaf R X)) :
    nativePlusInjectiveHomotopyMap R X (𝟙 K) = 𝟙 _ := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective _
    (nativePlusInjectiveComplex R X K)).injective
  rw [nativePlusInjectiveHomotopyMap_Qh, CategoryTheory.Functor.map_id]
  change (nativePlusReplacementDerivedIso R X K).inv ≫
    DerivedCategory.Q.map (𝟙 K.obj) ≫
    (nativePlusReplacementDerivedIso R X K).hom = 𝟙 _
  simp

lemma nativePlusInjectiveHomotopyMap_comp
    {K L M : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (g : L ⟶ M) :
    nativePlusInjectiveHomotopyMap R X (f ≫ g) =
      nativePlusInjectiveHomotopyMap R X f ≫ nativePlusInjectiveHomotopyMap R X g := by
  apply (CochainComplex.IsKInjective.Qh_map_bijective _
    (nativePlusInjectiveComplex R X M)).injective
  rw [CategoryTheory.Functor.map_comp, nativePlusInjectiveHomotopyMap_Qh,
    nativePlusInjectiveHomotopyMap_Qh, nativePlusInjectiveHomotopyMap_Qh]
  change (nativePlusReplacementDerivedIso R X K).inv ≫
    DerivedCategory.Q.map (f.hom ≫ g.hom) ≫
    (nativePlusReplacementDerivedIso R X M).hom = _
  simp [CategoryTheory.Functor.map_comp, Category.assoc]

def nativeBoundedBelowResolutionFunctor :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ HomotopyCategory (ModuleSheaf R X) (.up ℤ) where
  obj := nativePlusInjectiveHomotopyObj R X
  map := nativePlusInjectiveHomotopyMap R X
  map_id := nativePlusInjectiveHomotopyMap_id R X
  map_comp := nativePlusInjectiveHomotopyMap_comp R X

def nativeBoundedBelowGlobalSectionsFunctor :
    CochainComplex.Plus (ModuleSheaf R X) ⥤ HomotopyCategory (ModuleCat.{u} R) (.up ℤ) :=
  nativeBoundedBelowResolutionFunctor R X ⋙ (nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)

end CodexAIGC.MixedHodge.NativeModuleSheaves
