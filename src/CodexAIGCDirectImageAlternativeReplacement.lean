import CodexAIGCDirectImageCochainFunctor
import CodexAIGCDirectImageInjectives
import CodexAIGCNativeStrictReplacementNormalization
import CodexAIGCDirectImageComposition

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.DirectImageAlternativeReplacement
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafFilteredComplexData
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T)

def targetArrow (D J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] (u : D ⟶ J) [QuasiIso u.hom] :
    derivedDirectImagePlus R f D ⟶ directImagePlus R f J :=
  ObjectProperty.homMk (directImageComplexMap R f (NativeStrictReplacementNormalization.comparison R S D J u).hom)

instance targetArrow_quasiIso (D J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] [J.obj.IsKInjective] (u : D ⟶ J) [QuasiIso u.hom] :
    QuasiIso (targetArrow R f D J u).hom := by
  change QuasiIso (directImageComplexMap R f (NativeStrictReplacementNormalization.comparison R S D J u).hom)
  exact DirectImageCochainFunctor.map_quasiIso R f _

def targetHyperIso (D J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] [J.obj.IsKInjective] (u : D ⟶ J) [QuasiIso u.hom] (n : ℤ) :
    hypercohomology R T (derivedDirectImagePlus R f D) n ≅
      (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).obj (directImageComplex R f J.obj)).homology n := by
  letI := DirectImageInjectives.complex_kInjective R f J
  exact nativeHypercohomologyAnyReplacementIso R T (derivedDirectImagePlus R f D)
    (directImageComplex R f J.obj) (targetArrow R f D J u).hom n

theorem target_compare (D J : CochainComplex.Plus (ModuleSheaf R S))
    [∀ i : ℤ,Injective (J.obj.X i)] [J.obj.IsKInjective] (u : D ⟶ J) [QuasiIso u.hom] (n : ℤ) :
    (targetHyperIso R f D J u n).hom ≫ homologyMap (globalPushforwardComplexIso R f J.obj).hom n =
      (derivedDirectImageHyperIso R f D n).hom ≫
        (nativeHypercohomologyAnyReplacementIso R S D J.obj u.hom n).hom := by
  let E := derivedDirectImagePlus R f D
  let a := (targetArrow R f D J u).hom
  let c : nativePlusInjectiveComplex R S D ⟶ J.obj :=
    (NativeStrictReplacementNormalization.comparison R S D J u).hom
  let GT := (nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)
  let GS := (nativeGlobalSections R S).mapHomologicalComplex (.up ℤ)
  letI : E.obj.IsKInjective := derivedDirectImage_isKInjective R f D
  letI := DirectImageInjectives.complex_kInjective R f J
  let A := nativeHypercohomologyAnyReplacementIso R T E E.obj (𝟙 E.obj) n
  let B := targetHyperIso R f D J u n
  let eD := nativeHypercohomologyComputedIso R S D n
  let eJ := nativeHypercohomologyAnyReplacementIso R S D J.obj u.hom n
  have hc : A.hom ≫ homologyMap (GT.map a) n = B.hom := by
    have h := nativeHypercohomologyAnyReplacementIso_naturality R T (𝟙 E)
      E.obj (directImageComplex R f J.obj) (𝟙 E.obj) a a (by rfl) n
    simpa only [CategoryTheory.Functor.map_id,Category.id_comp, A, B, targetHyperIso, GT, a, E] using h.symm
  have hn := congrArg (fun m => homologyMap m n) (DirectImageComposition.globalIso_naturality R f c)
  simp only [homologyMap_comp] at hn
  have hD := NativeStrictReplacementNormalization.normalized R S D J u n
  have hD' : homologyMap (GS.map c) n = eD.inv ≫ eJ.hom := by
    apply (cancel_epi eD.hom).mp
    simpa only [Category.assoc,Iso.hom_inv_id_assoc] using hD
  calc
   _ = (A.hom ≫ homologyMap (GT.map a) n) ≫ homologyMap (globalPushforwardComplexIso R f J.obj).hom n :=
     congrArg (fun m => m ≫ homologyMap (globalPushforwardComplexIso R f J.obj).hom n) hc.symm
   _ = A.hom ≫ (homologyMap (GT.map a) n ≫ homologyMap (globalPushforwardComplexIso R f J.obj).hom n) := Category.assoc _ _ _
   _ = A.hom ≫ (homologyMap (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S D)).hom n ≫
       homologyMap (GS.map c) n) := congrArg (fun m => A.hom ≫ m) hn
   _ = A.hom ≫ (homologyMap (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S D)).hom n ≫
       (eD.inv ≫ eJ.hom)) := congrArg (fun m => A.hom ≫
         (homologyMap (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R S D)).hom n ≫ m)) hD'
   _ = _ := by
     dsimp only [derivedDirectImageHyperIso,Iso.trans_hom,Iso.symm_hom,CategoryTheory.Functor.mapIso_hom]
     simp only [Category.assoc]
     rfl

theorem formula (C : CochainComplex.Plus (ModuleSheaf R T))
    (D : CochainComplex.Plus (ModuleSheaf R S))
    (JC : CochainComplex.Plus (ModuleSheaf R T)) (JD : CochainComplex.Plus (ModuleSheaf R S))
    [JC.obj.IsKInjective] [JD.obj.IsKInjective] [∀ i : ℤ,Injective (JD.obj.X i)]
    (uC : C ⟶ JC) (uD : D ⟶ JD) [QuasiIso uC.hom] [QuasiIso uD.hom]
    (v : C ⟶ derivedDirectImagePlus R f D) (g : JC.obj ⟶ directImageComplex R f JD.obj)
    (square : v.hom ≫ (targetArrow R f D JD uD).hom = uC.hom ≫ g) (n : ℤ) :
    (hypercohomologyComparisonFunctor T R n).map v ≫ (derivedDirectImageHyperIso R f D n).hom ≫
        (nativeHypercohomologyAnyReplacementIso R S D JD.obj uD.hom n).hom =
      (nativeHypercohomologyAnyReplacementIso R T C JC.obj uC.hom n).hom ≫
        homologyMap (((nativeGlobalSections R T).mapHomologicalComplex (.up ℤ)).map g) n ≫
        homologyMap (globalPushforwardComplexIso R f JD.obj).hom n := by
  letI := DirectImageInjectives.complex_kInjective R f JD
  have h := nativeHypercohomologyAnyReplacementIso_naturality R T v JC.obj
    (directImageComplex R f JD.obj) uC.hom (targetArrow R f D JD uD).hom g square n
  have h' := congrArg (fun m => m ≫ homologyMap (globalPushforwardComplexIso R f JD.obj).hom n) h
  have hc := target_compare R f D JD uD n
  calc
   _ = (hypercohomologyComparisonFunctor T R n).map v ≫
       ((targetHyperIso R f D JD uD n).hom ≫ homologyMap (globalPushforwardComplexIso R f JD.obj).hom n) :=
     congrArg (fun m => (hypercohomologyComparisonFunctor T R n).map v ≫ m) hc.symm
   _ = _ := by simpa only [Category.assoc, targetHyperIso, hypercohomologyComparisonFunctor, Functor.comp_map, Functor.comp_obj] using h'

end CodexAIGC.DirectImageAlternativeReplacement
