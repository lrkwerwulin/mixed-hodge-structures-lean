import CodexAIGCNativeBoundedBelowReplacementChainMaps
import CodexAIGCNativeComplexDerivedGlobalSectionsComputation

/-! Prepared, unverified: the computed hypercohomology isomorphism
intertwines each actual map with its chosen replacement chain map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeHypercohomologyComputedIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
        ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
      (nativeHypercohomologyComputedIso R X L n).hom =
    (nativeHypercohomologyComputedIso R X K n).hom ≫
      HomologicalComplex.homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
          (nativeReplacementChainMap R X f)) n := by
  have h₁ := (nativeComplexDerivedGlobalSectionsFactors R X).hom.naturality f
  have h₂ := ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.naturality
    (nativeReplacementChainMap R X f)
  have h₃ := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.naturality
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (nativeReplacementChainMap R X f))
  have hc := nativeReplacementChainMap_class R X f
  have hΓ : (nativeBoundedBelowGlobalSectionsFunctor R X).map f =
      ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient (ModuleSheaf R X) (.up ℤ)).map
          (nativeReplacementChainMap R X f)) := by
    change ((nativeGlobalSections R X).mapHomotopyCategory (.up ℤ)).map
      (nativePlusInjectiveHomotopyMap R X f) = _
    rw [hc]
  simp only [Functor.comp_map] at h₁ h₂ h₃
  rw [hΓ] at h₁
  have ha := congrArg (fun t => t ≫
    ((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app
      (nativePlusInjectiveComplex R X L)) h₁
  have hb := congrArg (fun t => (nativeComplexDerivedGlobalSectionsFactors R X).hom.app K ≫ t) h₂
  simp only [Category.assoc] at ha hb
  have hab := congrArg
    ((HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map) (ha.trans hb)
  simp only [Functor.map_comp] at hab
  have hc₁ := congrArg (fun t => t ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app
      (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
        (nativePlusInjectiveComplex R X L))) hab
  have hc₂ := congrArg (fun t =>
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map
      ((nativeComplexDerivedGlobalSectionsFactors R X).hom.app K) ≫
    (HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n).map
      (((nativeGlobalSections R X).mapHomotopyCategoryFactors (.up ℤ)).hom.app
        (nativePlusInjectiveComplex R X K)) ≫ t) h₃
  simp only [Category.assoc] at hc₁ hc₂
  convert hc₁.trans hc₂ using 1
  all_goals try simp only [nativeHypercohomologyComputedIso,
    nativeComplexDerivedGlobalSectionsComputedIso, Iso.trans_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  all_goals rfl
end CodexAIGC.MixedHodge.NativeModuleSheaves
