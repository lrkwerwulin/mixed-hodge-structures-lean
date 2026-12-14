import CodexAIGCNativeBoundedBelowReplacementArrows

/-! Prepared and unverified: actual chain representatives of chosen
replacement maps, and their actual homotopy squares with replacement
inclusions. No strict commutation or derived naturality is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativeReplacementChainMap
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    nativePlusInjectiveComplex R X K ⟶ nativePlusInjectiveComplex R X L :=
  Classical.choose ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map_surjective
    (nativePlusInjectiveHomotopyMap R X f))

@[simp] theorem nativeReplacementChainMap_class
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map
      (nativeReplacementChainMap R X f) = nativePlusInjectiveHomotopyMap R X f :=
  Classical.choose_spec ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map_surjective
    (nativePlusInjectiveHomotopyMap R X f))

def nativeReplacementChainMap_homotopy
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    Homotopy
      (f.hom ≫ nativeComplexInjectiveReplacementι R X L.obj (nativePlusLowerBound R X L))
      (nativeComplexInjectiveReplacementι R X K.obj (nativePlusLowerBound R X K) ≫
        nativeReplacementChainMap R X f) :=
  HomotopyCategory.homotopyOfEq _ _ (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      nativeReplacementChainMap_class]
    exact nativePlusReplacementHomotopyArrow_naturality R X f)

end CodexAIGC.MixedHodge.NativeModuleSheaves