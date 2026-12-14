import CodexAIGCNativeHypercohomologyComputedMapNaturality

/-! Prepared, unverified: chosen actual replacement maps compute the
whole homotopy-valued derived map, before applying any Hn functor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeComplexDerivedGlobalSectionsComputedIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) :
    (nativeComplexDerivedGlobalSections R X).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
      (nativeComplexDerivedGlobalSectionsComputedIso R X L).hom =
    (nativeComplexDerivedGlobalSectionsComputedIso R X K).hom ≫
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          (nativeReplacementChainMap R X f)) := by
  have h₁ := (nativeComplexDerivedGlobalSectionsFactors R X).hom.naturality f
  have h₂ := ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.naturality
    (nativeReplacementChainMap R X f)
  have hc := nativeReplacementChainMap_class R X f
  have hΓ : (nativeBoundedBelowGlobalSectionsFunctor R X).map f =
      ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map
          (nativeReplacementChainMap R X f)) := by
    change ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
      (nativePlusInjectiveHomotopyMap R X f) = _
    rw [hc]
  simp only [Functor.comp_map] at h₁ h₂
  rw [hΓ] at h₁
  have ha := congrArg (fun t => t ≫
    ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app
      (nativePlusInjectiveComplex R X L)) h₁
  have hb := congrArg (fun t => (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫ t) h₂
  simp only [Category.assoc] at ha hb
  convert ha.trans hb using 1
  all_goals try simp only [nativeComplexDerivedGlobalSectionsComputedIso, Iso.trans_hom,
    Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves