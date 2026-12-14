import CodexAIGCNativeDerivedReplacementMapNaturality

/-! Prepared, unverified: actual hypercohomology computation is natural
for arbitrary genuine K-injective replacement squares. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace CodexAIGC.MixedHodge.NativeModuleSheaves
open CategoryTheory
universe u
variable (R : Type u) [Ring R] (X : TopCat.{u})

lemma nativeHypercohomologyAnyReplacementIso_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R X)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R X) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (u₁ : K.obj ⟶ J₁) (u₂ : L.obj ⟶ J₂) [QuasiIso u₁] [QuasiIso u₂]
    (g : J₁ ⟶ J₂) (square : f.hom ≫ u₂ = u₁ ≫ g) (n : ℤ) :
    (nativeHypercohomologyFunctor R X n).map
      ((CochainComplex.Plus.quasiIso (ModuleSheaf R X)).Q.map f) ≫
      (nativeHypercohomologyAnyReplacementIso R X L J₂ u₂ n).hom =
    (nativeHypercohomologyAnyReplacementIso R X K J₁ u₁ n).hom ≫
      HomologicalComplex.homologyMap
        (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g) n := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat.{u} R) (.up ℤ) n
  have h := congrArg H.map
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso_naturality R X f J₁ J₂ u₁ u₂ g square)
  simp only [Functor.map_comp] at h
  have hf := (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.naturality
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g)
  simp only [Functor.comp_map] at hf
  have h₁ := congrArg (fun t => t ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat.{u} R) (.up ℤ) n).hom.app _) h
  have h₂ := congrArg (fun t => H.map
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso R X K J₁ u₁).hom ≫ t) hf
  simp only [Category.assoc] at h₁ h₂
  convert h₁.trans h₂ using 1
  all_goals try simp only [nativeHypercohomologyAnyReplacementIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc]
  all_goals rfl

end CodexAIGC.MixedHodge.NativeModuleSheaves
