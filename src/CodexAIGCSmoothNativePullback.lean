import CodexAIGCSmoothPullbackAugmentation
import CodexAIGCSmoothPullbackSections
import CodexAIGCSmoothInjectiveModel
import CodexAIGCPetersSteenbrinkCh04Sec02Statements

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace CodexAIGC.SmoothNativePullback
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)
local instance (Z : AnalyticManifold) : (nativeGlobalSections ℂ Z.space).Additive :=
  Functor.additive_of_preserves_binary_products _

def preArrow : smoothSheafPlus Y ⟶ derivedDirectImagePlus ℂ f (smoothSheafPlus X) :=
  ObjectProperty.homMk (SmoothPullbackSheaf.map f hf ≫
    directImageComplexMap ℂ f (SmoothInjectiveModel.smoothAugmentation X).hom)

theorem target_degree (i : ℤ) :
    Injective ((derivedDirectImagePlus ℂ f (smoothSheafPlus X)).obj.X i) := by
  let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
  letI : P.PreservesInjectiveObjects := DirectImageInjectives.preserves ℂ f
  letI : Injective ((SmoothInjectiveModel.model X).obj.X i) := SmoothInjectiveModel.model_degree X i
  change Injective (P.obj ((SmoothInjectiveModel.model X).obj.X i))
  infer_instance

theorem exists_lift :
    ∃ g : SmoothInjectiveModel.model Y ⟶ derivedDirectImagePlus ℂ f (smoothSheafPlus X),
      SmoothInjectiveModel.smoothAugmentation Y ≫ g = preArrow f hf := by
  letI (i : ℤ) : Injective ((derivedDirectImagePlus ℂ f (smoothSheafPlus X)).obj.X i) := target_degree f i
  letI : Mono (SmoothInjectiveModel.smoothAugmentation Y) := by
    dsimp only [SmoothInjectiveModel.smoothAugmentation]
    infer_instance
  exact StrictInjectiveLift.exists_lift (SmoothInjectiveModel.smoothAugmentation Y) (preArrow f hf)

def lift := Classical.choose (exists_lift f hf)

theorem square :
    (SmoothInjectiveModel.smoothAugmentation Y).hom ≫ (lift f hf).hom =
      SmoothPullbackSheaf.map f hf ≫ directImageComplexMap ℂ f (SmoothInjectiveModel.smoothAugmentation X).hom :=
  congrArg (fun m => m.hom) (Classical.choose_spec (exists_lift f hf))

theorem constant_square :
    CoefficientContinuousCore.complexUnit ℂ f ≫
        directImageComplexMap ℂ f (SmoothInjectiveModel.augmentation X).hom =
      (SmoothInjectiveModel.augmentation Y).hom ≫ (lift f hf).hom := by
  change CoefficientContinuousCore.complexUnit ℂ f ≫
      directImageComplexMap ℂ f (constantSmoothAugmentation X ≫ (SmoothInjectiveModel.smoothAugmentation X).hom) =
    (constantSmoothAugmentation Y ≫ (SmoothInjectiveModel.smoothAugmentation Y).hom) ≫ (lift f hf).hom
  rw [DirectImageComposition.map_comp,← Category.assoc,SmoothPullbackAugmentation.complex]
  rw [Category.assoc,← square,← Category.assoc]

theorem formula (n : ℤ) :
    CoefficientContinuousCore.pullback ℂ f n ≫ (SmoothInjectiveModel.computation X n).hom =
      (SmoothInjectiveModel.computation Y n).hom ≫
        homologyMap (((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (lift f hf).hom) n ≫
        homologyMap (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom n := by
  exact CoefficientContinuousCore.alternative_formula ℂ f
    (SmoothInjectiveModel.model Y) (SmoothInjectiveModel.model X)
    (SmoothInjectiveModel.augmentation Y) (SmoothInjectiveModel.augmentation X)
    (lift f hf).hom (constant_square f hf) n

def modelSections (Z : AnalyticManifold) :
    smoothGlobal Z ⟶
      (((nativeGlobalSections ℂ Z.space).mapHomologicalComplex (.up ℤ)).obj (SmoothInjectiveModel.model Z).obj) :=
  SmoothSectionsModel.unit Z ≫
    ((nativeGlobalSections ℂ Z.space).mapHomologicalComplex (.up ℤ)).map
      (SmoothInjectiveModel.smoothAugmentation Z).hom

theorem sections_square :
    modelSections Y ≫ ((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (lift f hf).hom ≫
      (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom =
    SmoothDeRhamPullback.map X Y f hf ≫ modelSections X := by
  let G := (nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)
  have hs : G.map (SmoothInjectiveModel.smoothAugmentation Y).hom ≫ G.map (lift f hf).hom =
      G.map (SmoothPullbackSheaf.map f hf) ≫
        G.map (directImageComplexMap ℂ f (SmoothInjectiveModel.smoothAugmentation X).hom) := by
    rw [← G.map_comp,← G.map_comp,square]
  have hn := DirectImageComposition.globalIso_naturality ℂ f (SmoothInjectiveModel.smoothAugmentation X).hom
  change G.map (directImageComplexMap ℂ f (SmoothInjectiveModel.smoothAugmentation X).hom) ≫
      (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom =
    (globalPushforwardComplexIso ℂ f (smoothSheafDR X)).hom ≫
      ((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map
        (SmoothInjectiveModel.smoothAugmentation X).hom at hn
  simp only [modelSections,Category.assoc]
  rw [reassoc_of% hs,hn,reassoc_of% (SmoothPullbackSections.square f hf)]

theorem comparison_square (n : ℤ) :
    ModuleCat.ofHom (deRhamComparison Y n).toLinearMap ≫ CoefficientContinuousCore.pullback ℂ f n =
    homologyMap (SmoothDeRhamPullback.map X Y f hf) n ≫ ModuleCat.ofHom (deRhamComparison X n).toLinearMap := by
  apply (cancel_mono (SmoothInjectiveModel.computation X n).hom).mp
  calc
    (ModuleCat.ofHom (deRhamComparison Y n).toLinearMap ≫ CoefficientContinuousCore.pullback ℂ f n) ≫
        (SmoothInjectiveModel.computation X n).hom =
      ModuleCat.ofHom (deRhamComparison Y n).toLinearMap ≫
        (CoefficientContinuousCore.pullback ℂ f n ≫ (SmoothInjectiveModel.computation X n).hom) :=
      Category.assoc _ _ _
    _ = (ModuleCat.ofHom (deRhamComparison Y n).toLinearMap ≫ (SmoothInjectiveModel.computation Y n).hom) ≫
        homologyMap (((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (lift f hf).hom) n ≫
        homologyMap (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom n := by
      rw [formula f hf n]; simp only [Category.assoc]
    _ = homologyMap (modelSections Y) n ≫
        homologyMap (((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (lift f hf).hom) n ≫
        homologyMap (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom n := by
      rw [SmoothInjectiveModel.to_model]
      rfl
    _ = homologyMap (modelSections Y ≫
        ((nativeGlobalSections ℂ Y.space).mapHomologicalComplex (.up ℤ)).map (lift f hf).hom ≫
          (globalPushforwardComplexIso ℂ f (SmoothInjectiveModel.model X).obj).hom) n := by
      rw [homologyMap_comp,homologyMap_comp]
    _ = homologyMap (SmoothDeRhamPullback.map X Y f hf ≫ modelSections X) n :=
      congrArg (fun m => homologyMap m n) (sections_square f hf)
    _ = (homologyMap (SmoothDeRhamPullback.map X Y f hf) n ≫ ModuleCat.ofHom (deRhamComparison X n).toLinearMap) ≫
        (SmoothInjectiveModel.computation X n).hom := by
      rw [homologyMap_comp]
      change homologyMap (SmoothDeRhamPullback.map X Y f hf) n ≫ homologyMap
        (SmoothSectionsModel.unit X ≫ ((nativeGlobalSections ℂ X.space).mapHomologicalComplex (.up ℤ)).map
          (SmoothInjectiveModel.smoothAugmentation X).hom) n = _
      rw [← SmoothInjectiveModel.to_model,Category.assoc]

theorem complex_identification (k : ℕ) :
    (CoefficientContinuousCore.pullback ℂ f k).hom = cohomologyPullbackComplex X Y f hf k := by
  have hm := comparison_square f hf (k : ℤ)
  have he : (CoefficientContinuousCore.pullback ℂ f k).hom = SmoothDeRhamPullback.cohomologyMap X Y f hf k := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (deRhamComparison Y k).surjective x
    have hy := ConcreteCategory.congr_hom hm y
    change (CoefficientContinuousCore.pullback ℂ f k) (deRhamComparison Y k y) =
      deRhamComparison X k ((homologyMap (SmoothDeRhamPullback.map X Y f hf) k) y) at hy
    change (CoefficientContinuousCore.pullback ℂ f k) (deRhamComparison Y k y) =
      deRhamComparison X k ((homologyMap (SmoothDeRhamPullback.map X Y f hf) k)
        ((deRhamComparison Y k).symm (deRhamComparison Y k y)))
    rw [LinearEquiv.symm_apply_apply]
    exact hy
  apply (Classical.choose_spec (exists_cohomologyPullbackComplex X Y f hf k)).2
  intro a ha
  rw [he]
  exact SmoothDeRhamPullback.class_formula X Y f hf k a ha

end CodexAIGC.SmoothNativePullback
