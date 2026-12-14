import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCNativeDerivedReplacementHomotopyNaturality
import CodexAIGCNativeReplacementComparisonIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageRepresentative
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] (T : TopCat)

theorem anyReplacement_homotopy_naturality
    {K L : CochainComplex.Plus (ModuleSheaf R T)} (f : K ⟶ L)
    (J₁ J₂ : CochainComplex (ModuleSheaf R T) ℤ) [J₁.IsKInjective] [J₂.IsKInjective]
    (u₁ : K.obj ⟶ J₁) (u₂ : L.obj ⟶ J₂) [QuasiIso u₁] [QuasiIso u₂]
    (g : J₁ ⟶ J₂) (square : Homotopy (f.hom ≫ u₂) (u₁ ≫ g)) (n : ℤ) :
    (hypercohomologyComparisonFunctor T R n).map f ≫
      (nativeHypercohomologyAnyReplacementIso R T L J₂ u₂ n).hom =
    (nativeHypercohomologyAnyReplacementIso R T K J₁ u₁ n).hom ≫
      homologyMap (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map g) n := by
  let H := HomotopyCategory.homologyFunctor (ModuleCat R) (.up ℤ) n
  have h := congrArg H.map
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso_homotopy_naturality R T
      f J₁ J₂ u₁ u₂ g square)
  simp only [Functor.map_comp] at h
  have hf := (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (.up ℤ) n).hom.naturality
    (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map g)
  simp only [Functor.comp_map] at hf
  have h₁ := congrArg (fun t => t ≫
    (HomotopyCategory.homologyFunctorFactors (ModuleCat R) (.up ℤ) n).hom.app _) h
  have h₂ := congrArg (fun t => H.map
    (nativeComplexDerivedGlobalSectionsAnyReplacementIso R T K J₁ u₁).hom ≫ t) hf
  simp only [Category.assoc] at h₁ h₂
  convert h₁.trans h₂ using 1
  all_goals try simp only [nativeHypercohomologyAnyReplacementIso,Iso.trans_hom,
    Functor.mapIso_hom,Category.assoc]
  all_goals rfl

theorem formula {S : TopCat} (f : S ⟶ T)
    (C : CochainComplex.Plus (ModuleSheaf R T))
    (D : CochainComplex.Plus (ModuleSheaf R S))
    (u : C ⟶ derivedDirectImagePlus R f D)
    (l : nativePlusInjectiveComplex R T C ⟶ derivedDirectImageComplex R f D)
    (h : Homotopy u.hom (injectiveAugmentation R T C ≫ l)) (k : ℤ) :
    (hypercohomologyComparisonFunctor T R k).map u ≫ (derivedDirectImageHyperIso R f D k).hom =
    (nativeHypercohomologyComputedIso R T C k).hom ≫
      homologyMap ((((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map l) ≫
        (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S D)).hom) k ≫
      (nativeHypercohomologyComputedIso R S D k).inv := by
  let I := nativePlusInjectiveComplex R T C
  let E := derivedDirectImagePlus R f D
  let a := injectiveAugmentation R T C
  let G := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)
  letI : QuasiIso a := by dsimp [a,injectiveAugmentation]; infer_instance
  letI : E.obj.IsKInjective := derivedDirectImage_isKInjective R f D
  have hc : nativeHypercohomologyAnyReplacementIso R T C I a k =
      nativeHypercohomologyComputedIso R T C k := by
    dsimp only [I,a,injectiveAugmentation]
    simp only [nativeHypercohomologyAnyReplacementIso,
      nativeHypercohomologyComputedIso,nativeAnyReplacementIso_self]
    rfl
  have hs : Homotopy (u.hom ≫ 𝟙 E.obj) (a ≫ l) :=
    (Homotopy.ofEq (Category.comp_id u.hom)).trans h
  have hn := anyReplacement_homotopy_naturality R T u I E.obj a (𝟙 E.obj) l hs k
  rw [hc] at hn
  change (hypercohomologyComparisonFunctor T R k).map u ≫
    ((nativeHypercohomologyAnyReplacementIso R T E E.obj (𝟙 E.obj) k).hom ≫
      homologyMap (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S D)).hom k ≫
      (nativeHypercohomologyComputedIso R S D k).inv) = _
  rw [← Category.assoc,hn]
  simp only [homologyMap_comp,Category.assoc]

end CodexAIGC.DirectImageRepresentative
