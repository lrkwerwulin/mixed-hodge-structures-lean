import CodexAIGCNativeReplacementComparisonNaturality

/-! Prepared, unverified: actual derived global-sections comparison squares
for genuine K-injective replacements. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})
local instance : HasDerivedCategory (ModuleSheaf R X) :=
  HasDerivedCategory.standard (ModuleSheaf R X)

lemma nativeComplexDerivedGlobalSectionsAnyReplacementIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (u₁ : K.obj ⟶ J₁) (u₂ : L.obj ⟶ J₂) [QuasiIso u₁] [QuasiIso u₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ u₂ = u₁ ≫ g) :
    (nativeComplexDerivedGlobalSections R X).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
      (nativeComplexDerivedGlobalSectionsAnyReplacementIso R X L J₂ u₂).hom =
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso R X K J₁ u₁).hom ≫
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g) := by
  have hf := (nativeComplexDerivedGlobalSectionsFactors R X).hom.naturality f
  have hg := ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.naturality g
  have hr := congrArg
    (((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map)
    (nativeReplacementHomotopyIso_naturality R X f J₁ J₂ u₁ u₂ g square)
  simp only [Functor.map_comp] at hr
  simp only [Functor.comp_map] at hf hg
  simp only [nativeComplexDerivedGlobalSectionsAnyReplacementIso, Iso.trans_hom, Functor.mapIso_hom]
  calc
    _ = (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫
        (nativeBoundedBelowGlobalSectionsFunctor R X).map f ≫
        ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
          (nativeReplacementHomotopyIso R X L J₂ u₂).hom ≫
        ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app J₂ := by
      convert congrArg (fun t => t ≫
        ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
          (nativeReplacementHomotopyIso R X L J₂ u₂).hom ≫
        ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app J₂) hf using 1
      all_goals simp only [Category.assoc]
      all_goals rfl
    _ = _ := by
      change (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫
        (((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
          (nativePlusInjectiveHomotopyMap R X f) ≫
        ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
          (nativeReplacementHomotopyIso R X L J₂ u₂).hom ≫ _) = _
      have hrr := congrArg (fun t => (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫ t ≫
        ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app J₂) hr
      have hgg := congrArg (fun t => (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫
        ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
          (nativeReplacementHomotopyIso R X K J₁ u₁).hom ≫ t) hg
      simp only [Category.assoc] at hrr hgg
      convert hrr.trans hgg using 1
      all_goals simp only [Category.assoc]
      all_goals rfl
end CodexAIGC.MixedHodge.NativeModuleSheaves
