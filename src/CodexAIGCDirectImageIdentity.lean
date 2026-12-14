import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCNativeHypercohomologyAnyReplacementNaturality
import CodexAIGCNativeReplacementComparisonIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageIdentity
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
  MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] (T : TopCat)

def complexIso (C : CochainComplex (ModuleSheaf R T) ℤ) :
    directImageComplex R (𝟙 T) C ≅ C :=
  Hom.isoOfComponents (fun n => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp [directImageComplex,CochainComplex.of.d]
    rfl)

theorem complexIso_hom_f (C : CochainComplex (ModuleSheaf R T) ℤ) (n : ℤ) :
    (complexIso R T C).hom.f n = 𝟙 _ := rfl

theorem globalIso_hom (C : CochainComplex (ModuleSheaf R T) ℤ) :
    (globalPushforwardComplexIso R (𝟙 T) C).hom =
      ((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map
        (complexIso R T C).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (globalPushforwardIso R (𝟙 T) (C.X n)).hom =
    (nativeGlobalSections R T).map (𝟙 (C.X n))
  simp [globalPushforwardIso]
  change ((globalSectionsWholeIso T R).app (C.X n)).hom ≫
    ((globalSectionsWholeIso T R).app (C.X n)).inv = 𝟙 _
  exact ((globalSectionsWholeIso T R).app (C.X n)).hom_inv_id

theorem normalized_hyper_identity (C : CochainComplex.Plus (ModuleSheaf R T)) (k : ℤ) :
    (hypercohomologyComparisonFunctor T R k).map
        (ObjectProperty.homMk (injectiveAugmentation R T C ≫
          (complexIso R T (nativePlusInjectiveComplex R T C)).inv) :
            C ⟶ derivedDirectImagePlus R (𝟙 T) C) ≫
      (derivedDirectImageHyperIso R (𝟙 T) C k).hom = 𝟙 _ := by
  let I := nativePlusInjectiveComplex R T C
  let D := derivedDirectImagePlus R (𝟙 T) C
  let E := complexIso R T I
  let a := injectiveAugmentation R T C
  let v : C ⟶ D := ObjectProperty.homMk (a ≫ E.inv)
  let G := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)
  letI : QuasiIso a := by
    dsimp [a,injectiveAugmentation]
    infer_instance
  letI : D.obj.IsKInjective := derivedDirectImage_isKInjective R (𝟙 T) C
  have hc : nativeHypercohomologyAnyReplacementIso R T C I a k =
      nativeHypercohomologyComputedIso R T C k := by
    dsimp only [I,a,injectiveAugmentation]
    simp only [nativeHypercohomologyAnyReplacementIso,
      nativeHypercohomologyComputedIso,nativeAnyReplacementIso_self]
    rfl
  have hn := nativeHypercohomologyAnyReplacementIso_naturality R T v I D.obj
    a (𝟙 D.obj) E.inv (by change (a ≫ E.inv) ≫ 𝟙 _ = a ≫ E.inv; exact Category.comp_id _) k
  rw [hc] at hn
  have hn' : (hypercohomologyComparisonFunctor T R k).map v ≫
      (nativeHypercohomologyAnyReplacementIso R T D D.obj (𝟙 D.obj) k).hom =
    (nativeHypercohomologyComputedIso R T C k).hom ≫
      homologyMap (G.map E.inv) k := hn
  have hmaps : homologyMap (G.map E.inv) k ≫
      homologyMap (G.map E.hom) k = 𝟙 _ := by
    rw [← homologyMap_comp,← G.map_comp,E.inv_hom_id,G.map_id,homologyMap_id]
  change (hypercohomologyComparisonFunctor T R k).map v ≫
    ((nativeHypercohomologyAnyReplacementIso R T D D.obj (𝟙 D.obj) k).hom ≫
      homologyMap (globalPushforwardComplexIso R (𝟙 T) I).hom k ≫
        (nativeHypercohomologyComputedIso R T C k).inv) = _
  rw [globalIso_hom]
  rw [← Category.assoc,hn']
  have hcancel := congrArg (fun m => (nativeHypercohomologyComputedIso R T C k).hom ≫
    m ≫ (nativeHypercohomologyComputedIso R T C k).inv) hmaps
  simp only [Category.assoc,Category.id_comp] at hcancel
  exact hcancel.trans (nativeHypercohomologyComputedIso R T C k).hom_inv_id

end CodexAIGC.DirectImageIdentity
