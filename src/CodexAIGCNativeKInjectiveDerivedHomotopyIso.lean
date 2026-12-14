import CodexAIGCNativeComplexDerivedReplacementDictionary

/-! Genuine derived isomorphisms between K-injective complexes induce actual
isomorphisms in the homotopy category, with proved inverse equations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativeKInjectiveHomotopyIsoOfDerivedIso
    (K L : CochainComplex (ModuleSheaf R X) ℤ) [K.IsKInjective] [L.IsKInjective]
    (e : DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K) ≅
      DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L)) :
    (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K ≅
      (HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L where
  hom := (nativeKInjectiveHomEquiv R X K L).symm e.hom
  inv := (nativeKInjectiveHomEquiv R X L K).symm e.inv
  hom_inv_id := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ K).injective
    rw [CategoryTheory.Functor.map_comp, nativeKInjectiveHomEquiv_symm_map,
      nativeKInjectiveHomEquiv_symm_map, CategoryTheory.Functor.map_id]
    exact e.hom_inv_id
  inv_hom_id := by
    apply (CochainComplex.IsKInjective.Qh_map_bijective _ L).injective
    rw [CategoryTheory.Functor.map_comp, nativeKInjectiveHomEquiv_symm_map,
      nativeKInjectiveHomEquiv_symm_map, CategoryTheory.Functor.map_id]
    exact e.inv_hom_id

end CodexAIGC.MixedHodge.NativeModuleSheaves
