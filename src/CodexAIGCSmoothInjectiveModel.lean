import CodexAIGCSmoothComparisonNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SmoothInjectiveModel
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
local instance (X : AnalyticManifold) : (nativeGlobalSections ℂ X.space).Additive :=
  Functor.additive_of_preserves_binary_products _

def model (X : AnalyticManifold) := NativeStrictReplacementComparison.chosenPlus ℂ X.space (smoothSheafPlus X)

instance model_kInjective (X : AnalyticManifold) : (model X).obj.IsKInjective :=
  NativeStrictReplacementNormalization.chosen_kInjective ℂ X.space (smoothSheafPlus X)

instance model_degree (X : AnalyticManifold) (i : ℤ) : Injective ((model X).obj.X i) := by
  let D := smoothSheafPlus X
  letI : D.obj.IsStrictlyGE (nativePlusLowerBound ℂ X.space D) := nativePlusLowerBound_isStrictlyGE ℂ X.space D
  exact nativeComplexInjectiveReplacement_degree_injective ℂ X.space D.obj (nativePlusLowerBound ℂ X.space D) i

def smoothAugmentation (X : AnalyticManifold) : smoothSheafPlus X ⟶ model X :=
  NativeStrictReplacementComparison.augmentation ℂ X.space (smoothSheafPlus X)

instance smoothAugmentation_quasiIso (X : AnalyticManifold) : QuasiIso (smoothAugmentation X).hom := by
  dsimp only [smoothAugmentation]
  infer_instance

def augmentation (X : AnalyticManifold) : constantPlus ℂ X.space ⟶ model X :=
  SmoothComparisonNormalization.constantAugmentation X ≫ smoothAugmentation X

instance augmentation_quasiIso (X : AnalyticManifold) : QuasiIso (augmentation X).hom := by
  change QuasiIso ((SmoothComparisonNormalization.constantAugmentation X).hom ≫ (smoothAugmentation X).hom)
  infer_instance

def computation (X : AnalyticManifold) (n : ℤ) :
    ordinaryCohomology ℂ X.space n ≅
      (((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).obj (model X).obj).homology n :=
  nativeHypercohomologyAnyReplacementIso ℂ X.space (constantPlus ℂ X.space)
    (model X).obj (augmentation X).hom n

theorem augmentation_computed (X : AnalyticManifold) (n : ℤ) :
    (hypercohomologyComparisonFunctor X.space ℂ n).map (SmoothComparisonNormalization.constantAugmentation X) ≫
      (nativeHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X) n).hom =
    (computation X n).hom := by
  let a := SmoothComparisonNormalization.constantAugmentation X
  let u := smoothAugmentation X
  have hs := NativeStrictReplacementNormalization.self ℂ X.space (smoothSheafPlus X) n
  change nativeHypercohomologyAnyReplacementIso ℂ X.space (smoothSheafPlus X)
    (model X).obj u.hom n = nativeHypercohomologyComputedIso ℂ X.space (smoothSheafPlus X) n at hs
  have hn := nativeHypercohomologyAnyReplacementIso_naturality ℂ X.space a
    (model X).obj (model X).obj (augmentation X).hom u.hom (𝟙 _)
    (show a.hom ≫ u.hom = (augmentation X).hom ≫ 𝟙 _ from (Category.comp_id _).symm) n
  rw [hs] at hn
  simpa only [CategoryTheory.Functor.map_id,homologyMap_id,Category.comp_id,computation] using! hn

theorem to_model (X : AnalyticManifold) (n : ℤ) :
    ModuleCat.ofHom (deRhamComparison X n).toLinearMap ≫ (computation X n).hom =
    homologyMap (SmoothSectionsModel.unit X ≫
      ((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map (smoothAugmentation X).hom) n := by
  rw [← augmentation_computed,← Category.assoc,SmoothComparisonNormalization.comparison_computed]
  rw [homologyMap_comp]
  dsimp only [nativeAcyclicHypercohomologyComputedIso,Iso.trans_inv,Iso.symm_inv]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

end CodexAIGC.SmoothInjectiveModel
