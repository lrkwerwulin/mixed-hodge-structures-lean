import CodexAIGCNativeGlobalSectionsKInjectiveMaps

/-! Actual derived-category comparison and hom-set dictionaries for the
constructed injective replacement, using the proved K-injective full-faithfulness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

def nativeComplexReplacementDerivedIso
    (K : CochainComplex (ModuleSheaf R X) ℤ) (d : ℤ) [K.IsStrictlyGE d] :
    DerivedCategory.Q.obj K ≅ DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj
        (nativeComplexInjectiveReplacement R X K d)) := by
  letI : IsIso (DerivedCategory.Q.map (nativeComplexInjectiveReplacementι R X K d)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleSheaf R X) _).mpr inferInstance
  exact asIso (DerivedCategory.Q.map (nativeComplexInjectiveReplacementι R X K d)) ≪≫
    ((DerivedCategory.quotientCompQhIso (ModuleSheaf R X)).app
      (nativeComplexInjectiveReplacement R X K d)).symm

def nativeKInjectiveHomEquiv
    (K L : CochainComplex (ModuleSheaf R X) ℤ) [L.IsKInjective] :
    (((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K) ⟶
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L)) ≃
    (DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K) ⟶
      DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L)) :=
  Equiv.ofBijective DerivedCategory.Qh.map
    (CochainComplex.IsKInjective.Qh_map_bijective _ L)

@[simp] lemma nativeKInjectiveHomEquiv_apply
    (K L : CochainComplex (ModuleSheaf R X) ℤ) [L.IsKInjective]
    (f : ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K) ⟶
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L)) :
    nativeKInjectiveHomEquiv R X K L f = DerivedCategory.Qh.map f := rfl

@[simp] lemma nativeKInjectiveHomEquiv_symm_map
    (K L : CochainComplex (ModuleSheaf R X) ℤ) [L.IsKInjective]
    (f : DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj K) ⟶
      DerivedCategory.Qh.obj
      ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).obj L)) :
    DerivedCategory.Qh.map ((nativeKInjectiveHomEquiv R X K L).symm f) = f :=
  (nativeKInjectiveHomEquiv R X K L).apply_symm_apply f

end CodexAIGC.MixedHodge.NativeModuleSheaves
