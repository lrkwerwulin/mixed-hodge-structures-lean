import CodexAIGCPetersSteenbrinkCh04DerivedCohomology
import CodexAIGCNativeStrictReplacementNormalization
import CodexAIGCStrictInjectiveLift
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality
import CodexAIGCSingleDegreeChainMap
import CodexAIGCDirectImageInjectives
import CodexAIGCDirectImageRepresentative
import CodexAIGCNormalizedConstantComposition
import CodexAIGCKInjectiveLift
import CodexAIGCDirectImageAlternativeReplacement

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.CoefficientContinuousCore
open MixedHodge MixedHodge.PetersSteenbrink.Ch04
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
private theorem exists_constantDirectImageUnit (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantSheaf R T ⟶
      (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S),
      ∀ (V : Opens T) (r : R),
        (u.hom.app (op V)).hom (((constantSectionUnit R T).app (op V)).hom r) =
          (((constantSectionUnit R S).app
            (op (Opens.comap f.hom V))).hom r) := by
  let B := (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R S)
  let v : (Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R) ⟶ B.obj :=
    Functor.whiskerLeft (Opens.map f).op (constantSectionUnit R S)
  let E := (sheafificationAdjunction (Opens.grothendieckTopology T)
    (ModuleCat R)).homEquiv ((Functor.const (Opens T)ᵒᵖ).obj (ModuleCat.of R R)) B
  refine ⟨E.symm v, ?_, ?_⟩
  · intro V r
    have h := E.apply_symm_apply v
    rw [Adjunction.homEquiv_unit] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) r
  · intro u hu
    apply E.injective
    rw [E.apply_symm_apply]
    apply NatTrans.ext
    funext V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    exact hu V.unop r

private def constantDirectImageUnit (R : Type) [CommRing R] {S T : TopCat} (f : S ⟶ T) :=
  Classical.choose (exists_constantDirectImageUnit R f)

private theorem exists_constantDirectImageComplex (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    ∃! u : constantComplex R T ⟶ directImageComplex R f (constantComplex R S),
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        constantDirectImageUnit R f ≫
        (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv :=
  by
    let F : ModuleSheaf R S ⥤ ModuleSheaf R T := TopCat.Sheaf.pushforward (ModuleCat R) f
    letI : F.IsRightAdjoint :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat R) f).isRightAdjoint
    let C : CochainComplex (ModuleSheaf R T) ℤ := directImageComplex R f (constantComplex R S)
    letI : CochainComplex.IsStrictlyLE C 0 := by
      refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
      intro i hi
      exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
        (constantSheaf R S) i (by omega))
    exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R T) C
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
        constantDirectImageUnit R f ≫
          F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R S)).inv)

private def constantToDerivedDirectImage (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) :
    constantPlus R T ⟶ derivedDirectImagePlus R f (constantPlus R S) :=
  ⟨Classical.choose (exists_constantDirectImageComplex R f) ≫
    directImageToDerived R f (constantPlus R S)⟩

private def ordinaryContinuousPullback (R : Type) [CommRing R]
    {S T : TopCat} (f : S ⟶ T) (k : ℤ) :
    ordinaryCohomology R T k ⟶ ordinaryCohomology R S k :=
  (hypercohomologyComparisonFunctor T R k).map (constantToDerivedDirectImage R f) ≫
    (derivedDirectImageHyperIso R f (constantPlus R S) k).hom


private theorem exists_constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :
    ∃! u : constantComplex R T ⟶ (restrictComplex T f).obj (constantComplex S T),
      u.f 0 =
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
          constantCoefficient T f ≫
          (restrict T f).map
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv := by
  let F : ModuleSheaf S T ⥤ ModuleSheaf R T := restrict T f
  let C : CochainComplex (ModuleSheaf R T) ℤ := (restrictComplex T f).obj (constantComplex S T)
  letI : CochainComplex.IsStrictlyLE C 0 := by
    refine (CochainComplex.isStrictlyLE_iff C 0).2 ?_
    intro i hi
    exact F.map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (constantSheaf S T) i (by omega))
  exact CodexAIGC.SingleDegreeChainMap.exists_map (constantSheaf R T) C
    ((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R T)).hom ≫
      constantCoefficient T f ≫
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf S T)).inv)

private def constantCoefficientComplex {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) :=
  Classical.choose (exists_constantCoefficientComplex T f)

private def ordinaryCoefficientComparison {R S : Type} [CommRing R] [CommRing S]
    (T : TopCat) (f : R →+* S) (hf : f.Flat) (k : ℤ) :
    (ModuleCat.extendScalars f).obj (ordinaryCohomology R T k) ⟶ ordinaryCohomology S T k :=
  sourceLinearSheafHypercohomologyMate T f hf
    (.direct ⟨constantCoefficientComplex T f⟩) k


namespace CoefficientInjectiveLift

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat.{0}) (σ : R →+* S) (hσ : σ.Flat)

private def restrictedChosen (D : CochainComplex.Plus (ModuleSheaf S X)) :
    CochainComplex.Plus (ModuleSheaf R X) :=
  restrictPlus X σ (NativeStrictReplacementComparison.chosenPlus S X D)

include hσ in
private theorem restricted_degree (D : CochainComplex.Plus (ModuleSheaf S X)) (i : ℤ) :
    Injective ((restrictedChosen X σ D).obj.X i) := by
  letI : (restrict X σ).PreservesInjectiveObjects := nativeFlatRestriction_preservesInjectiveObjects X σ hσ
  letI : D.obj.IsStrictlyGE (nativePlusLowerBound S X D) := nativePlusLowerBound_isStrictlyGE S X D
  letI : Injective ((nativePlusInjectiveComplex S X D).X i) :=
    nativeComplexInjectiveReplacement_degree_injective S X D.obj (nativePlusLowerBound S X D) i
  change Injective ((restrict X σ).obj ((nativePlusInjectiveComplex S X D).X i))
  infer_instance

include hσ in
private theorem restricted_kInjective (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (restrictedChosen X σ D).obj.IsKInjective := by
  obtain ⟨n,hn⟩ := (restrictedChosen X σ D).property
  letI := hn
  letI (i : ℤ) : Injective ((restrictedChosen X σ D).obj.X i) := restricted_degree X σ hσ D i
  exact CochainComplex.isKInjective_of_injective (restrictedChosen X σ D).obj n

private def restrictedAugmentation (D : CochainComplex.Plus (ModuleSheaf S X)) :
    restrictPlus X σ D ⟶ restrictedChosen X σ D :=
  restrictPlusMap X σ (NativeStrictReplacementComparison.augmentation S X D)

private instance restrictedAugmentation_quasiIso (D : CochainComplex.Plus (ModuleSheaf S X)) :
    QuasiIso (restrictedAugmentation X σ D).hom := by
  change QuasiIso (((restrict X σ).mapHomologicalComplex (.up ℤ)).map
    (NativeStrictReplacementComparison.augmentation S X D).hom)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

include hσ in
private theorem exists_lift (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :
    ∃ g : NativeStrictReplacementComparison.chosenPlus R X C ⟶ restrictedChosen X σ D,
      NativeStrictReplacementComparison.augmentation R X C ≫ g = p ≫ restrictedAugmentation X σ D := by
  letI (i : ℤ) : Injective ((restrictedChosen X σ D).obj.X i) := restricted_degree X σ hσ D i
  exact StrictInjectiveLift.exists_lift (NativeStrictReplacementComparison.augmentation R X C)
    (p ≫ restrictedAugmentation X σ D)

private def lift (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :=
  Classical.choose (exists_lift X σ hσ C D p)

private theorem square (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) :
    NativeStrictReplacementComparison.augmentation R X C ≫ lift X σ hσ C D p =
      p ≫ restrictedAugmentation X σ D := Classical.choose_spec (exists_lift X σ hσ C D p)


end CoefficientInjectiveLift

namespace CoefficientComputationNormalization

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (X : TopCat.{0}) (σ : R →+* S) (hσ : σ.Flat)
local instance : (nativeGlobalSections R X).Additive := Functor.additive_of_preserves_binary_products _
local instance : (nativeGlobalSections S X).Additive := Functor.additive_of_preserves_binary_products _
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

private def sectionsIso (D : CochainComplex.Plus (ModuleSheaf S X)) :
    (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).obj
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj) ≅
    (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
      (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D))) :=
  (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X σ) (.up ℤ)).app (nativePlusInjectiveComplex S X D)

private theorem flat_computed (D : CochainComplex.Plus (ModuleSheaf S X)) (n : ℤ) :
    letI := CoefficientInjectiveLift.restricted_kInjective X σ hσ D
    (flatRestrictHypercohomologyIso X σ hσ D n).hom ≫
      (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S X D n).hom =
    (nativeHypercohomologyAnyReplacementIso R X (restrictPlus X σ D)
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj
      (CoefficientInjectiveLift.restrictedAugmentation X σ D).hom n).hom ≫
      homologyMap (sectionsIso X σ D).hom n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D)) n).hom := by
  dsimp only [flatRestrictHypercohomologyIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom]
  simp only [Category.assoc]
  rw [← Functor.map_comp,Iso.inv_hom_id,CategoryTheory.Functor.map_id,Category.comp_id]
  rfl

private theorem mate_adjoint (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) (n : ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
      (sourceLinearSheafHypercohomologyMate X σ hσ (.direct p) n) =
      (hypercohomologyComparisonFunctor X R n).map p ≫ (flatRestrictHypercohomologyIso X σ hσ D n).hom := by
  unfold sourceLinearSheafHypercohomologyMate
  rw [Equiv.apply_symm_apply,Comparison.PseudoMorphism.realize_direct]

private theorem normalized (C : CochainComplex.Plus (ModuleSheaf R X))
    (D : CochainComplex.Plus (ModuleSheaf S X)) (p : C ⟶ restrictPlus X σ D) (n : ℤ) :
    ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
      (sourceLinearSheafHypercohomologyMate X σ hσ (.direct p) n) ≫
        (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S X D n).hom =
    (nativeHypercohomologyComputedIso R X C n).hom ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientInjectiveLift.lift X σ hσ C D p).hom) n ≫
      homologyMap (sectionsIso X σ D).hom n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj (nativePlusInjectiveComplex S X D)) n).hom := by
  letI := CoefficientInjectiveLift.restricted_kInjective X σ hσ D
  let IR := NativeStrictReplacementComparison.chosenPlus R X C
  let JS := CoefficientInjectiveLift.restrictedChosen X σ D
  let aR := NativeStrictReplacementComparison.augmentation R X C
  let aS := CoefficientInjectiveLift.restrictedAugmentation X σ D
  let c := CoefficientInjectiveLift.lift X σ hσ C D p
  have hs := congrArg (fun m => m.hom) (CoefficientInjectiveLift.square X σ hσ C D p)
  have hn := nativeHypercohomologyAnyReplacementIso_naturality R X p IR.obj JS.obj aR.hom aS.hom c.hom hs.symm n
  have he := NativeStrictReplacementNormalization.self R X C n
  change nativeHypercohomologyAnyReplacementIso R X C IR.obj aR.hom n =
    nativeHypercohomologyComputedIso R X C n at he
  rw [he] at hn
  change (hypercohomologyComparisonFunctor X R n).map p ≫
    (nativeHypercohomologyAnyReplacementIso R X (restrictPlus X σ D)
      (CoefficientInjectiveLift.restrictedChosen X σ D).obj
      (CoefficientInjectiveLift.restrictedAugmentation X σ D).hom n).hom =
    (nativeHypercohomologyComputedIso R X C n).hom ≫
      homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientInjectiveLift.lift X σ hσ C D p).hom) n at hn
  rw [mate_adjoint,Category.assoc,flat_computed,← Category.assoc,← Category.assoc,hn]
  simp only [Category.assoc]


end CoefficientComputationNormalization

namespace CoefficientDirectImage

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {Y X : TopCat.{0}} (f : Y ⟶ X)

private def complexIso (C : CochainComplex (ModuleSheaf S Y) ℤ) :
    (restrictComplex X σ).obj (directImageComplex S f C) ≅
      directImageComplex R f ((restrictComplex Y σ).obj C) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    have hj : i+1=j := hij
    subst j
    simp only [restrictComplex,Functor.mapHomologicalComplex_obj_d,directImageComplex,CochainComplex.of_d]
    rfl)

private theorem map_naturality {C D : CochainComplex (ModuleSheaf S Y) ℤ} (u : C ⟶ D) :
    (restrictComplex X σ).map (directImageComplexMap S f u) ≫ (complexIso σ f D).hom =
      (complexIso σ f C).hom ≫ directImageComplexMap R f ((restrictComplex Y σ).map u) := by
  apply HomologicalComplex.hom_ext
  intro n
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  rw [Category.comp_id,Category.id_comp]
  rfl

private def globalSectionsIso (Z : TopCat.{0}) (C : CochainComplex (ModuleSheaf S Z) ℤ) :
    (((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).obj ((restrictComplex Z σ).obj C)) ≅
      (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
        (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj C)) :=
  (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso Z σ) (.up ℤ)).app C


end CoefficientDirectImage

namespace ConstantCoefficientPullbackSquare

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {Y X : TopCat.{0}} (f : Y ⟶ X)

private theorem sheaf :
    constantDirectImageUnit R f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map (constantCoefficient Y σ) =
      constantCoefficient X σ ≫ (restrict X σ).map (constantDirectImageUnit S f) := by
  apply NormalizedConstantComposition.map_ext R X
  intro V r
  change ((constantCoefficient Y σ).hom.app (op (Opens.comap f.hom V))).hom
      (((constantDirectImageUnit R f).hom.app (op V)).hom (((constantSectionUnit R X).app (op V)).hom r)) =
    ((constantDirectImageUnit S f).hom.app (op V)).hom
      (((constantCoefficient X σ).hom.app (op V)).hom (((constantSectionUnit R X).app (op V)).hom r))
  have hdR := (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 V r
  have hcY := (Classical.choose_spec (exists_constantCoefficient Y σ)).1 (Opens.comap f.hom V) r
  have hcX := (Classical.choose_spec (exists_constantCoefficient X σ)).1 V r
  have hdS := (Classical.choose_spec (exists_constantDirectImageUnit S f)).1 V (σ r)
  change ((constantDirectImageUnit R f).hom.app (op V)).hom
    (((constantSectionUnit R X).app (op V)).hom r) = _ at hdR
  change ((constantCoefficient Y σ).hom.app (op (Opens.comap f.hom V))).hom
    (((constantSectionUnit R Y).app (op (Opens.comap f.hom V))).hom r) = _ at hcY
  change ((constantCoefficient X σ).hom.app (op V)).hom
    (((constantSectionUnit R X).app (op V)).hom r) = _ at hcX
  change ((constantDirectImageUnit S f).hom.app (op V)).hom
    (((constantSectionUnit S X).app (op V)).hom (σ r)) = _ at hdS
  rw [hdR,hcY,hcX,hdS]

private theorem complex :
    Classical.choose (exists_constantDirectImageComplex R f) ≫
      directImageComplexMap R f (constantCoefficientComplex Y σ) =
      constantCoefficientComplex X σ ≫
        (restrictComplex X σ).map (Classical.choose (exists_constantDirectImageComplex S f)) ≫
        (CoefficientDirectImage.complexIso σ f (constantComplex S Y)).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n=0
  · subst n
    let PR := TopCat.Sheaf.pushforward (ModuleCat R) f
    let PS := TopCat.Sheaf.pushforward (ModuleCat S) f
    let TX := restrict X σ
    let TY := restrict Y σ
    let rX := singleObjXSelf (.up ℤ) 0 (constantSheaf R X)
    let rY := singleObjXSelf (.up ℤ) 0 (constantSheaf R Y)
    let sX := singleObjXSelf (.up ℤ) 0 (constantSheaf S X)
    let sY := singleObjXSelf (.up ℤ) 0 (constantSheaf S Y)
    have hdR := (Classical.choose_spec (exists_constantDirectImageComplex R f)).1
    have hdS := (Classical.choose_spec (exists_constantDirectImageComplex S f)).1
    have hcX := (Classical.choose_spec (exists_constantCoefficientComplex X σ)).1
    have hcY := (Classical.choose_spec (exists_constantCoefficientComplex Y σ)).1
    change (constantCoefficientComplex X σ).f 0 = _ at hcX
    change (constantCoefficientComplex Y σ).f 0 = _ at hcY
    change (Classical.choose (exists_constantDirectImageComplex R f)).f 0 ≫
      PR.map ((constantCoefficientComplex Y σ).f 0) =
      (constantCoefficientComplex X σ).f 0 ≫
        TX.map ((Classical.choose (exists_constantDirectImageComplex S f)).f 0) ≫ 𝟙 _
    rw [Category.comp_id,hdR,hdS,hcX,hcY]
    change (rX.hom ≫ constantDirectImageUnit R f ≫ PR.map rY.inv) ≫
      PR.map (rY.hom ≫ constantCoefficient Y σ ≫ TY.map sY.inv) =
      (rX.hom ≫ constantCoefficient X σ ≫ TX.map sX.inv) ≫
        TX.map (sX.hom ≫ constantDirectImageUnit S f ≫ PS.map sY.inv)
    have hY : PR.map rY.inv ≫ PR.map rY.hom = 𝟙 _ := by
      rw [← PR.map_comp,rY.inv_hom_id,CategoryTheory.Functor.map_id]
    have hX : TX.map sX.inv ≫ TX.map sX.hom = 𝟙 _ := by
      rw [← TX.map_comp,sX.inv_hom_id,CategoryTheory.Functor.map_id]
    simp only [CategoryTheory.Functor.map_comp,Category.assoc]
    rw [reassoc_of% hY,reassoc_of% hX,reassoc_of% (sheaf σ f)]
    rfl
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf R X) n hn).eq_of_src _ _


end ConstantCoefficientPullbackSquare

namespace ContinuousInjectiveLift

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {Y X : TopCat.{0}} (f : Y ⟶ X)

private theorem target_degree (i : ℤ) :
    Injective ((derivedDirectImagePlus R f (constantPlus R Y)).obj.X i) := by
  let D := constantPlus R Y
  letI : D.obj.IsStrictlyGE (nativePlusLowerBound R Y D) := nativePlusLowerBound_isStrictlyGE R Y D
  letI : Injective ((nativePlusInjectiveComplex R Y D).X i) :=
    nativeComplexInjectiveReplacement_degree_injective R Y D.obj (nativePlusLowerBound R Y D) i
  letI : (TopCat.Sheaf.pushforward (ModuleCat R) f).PreservesInjectiveObjects :=
    DirectImageInjectives.preserves R f
  change Injective ((TopCat.Sheaf.pushforward (ModuleCat R) f).obj ((nativePlusInjectiveComplex R Y D).X i))
  infer_instance

private theorem exists_lift :
    ∃ g : NativeStrictReplacementComparison.chosenPlus R X (constantPlus R X) ⟶
        derivedDirectImagePlus R f (constantPlus R Y),
      NativeStrictReplacementComparison.augmentation R X (constantPlus R X) ≫ g =
        constantToDerivedDirectImage R f := by
  letI (i : ℤ) : Injective ((derivedDirectImagePlus R f (constantPlus R Y)).obj.X i) := target_degree R f i
  exact StrictInjectiveLift.exists_lift
    (NativeStrictReplacementComparison.augmentation R X (constantPlus R X)) (constantToDerivedDirectImage R f)

private def lift := Classical.choose (exists_lift R f)

private theorem square :
    NativeStrictReplacementComparison.augmentation R X (constantPlus R X) ≫ lift R f =
      constantToDerivedDirectImage R f := Classical.choose_spec (exists_lift R f)

private theorem formula (n : ℤ) :
    ordinaryContinuousPullback R f n =
      (nativeHypercohomologyComputedIso R X (constantPlus R X) n).hom ≫
        homologyMap ((((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map (lift R f).hom) ≫
          (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R Y (constantPlus R Y))).hom) n ≫
        (nativeHypercohomologyComputedIso R Y (constantPlus R Y) n).inv := by
  have hs := congrArg (fun m => m.hom) (square R f)
  change injectiveAugmentation R X (constantPlus R X) ≫ (lift R f).hom =
    (constantToDerivedDirectImage R f).hom at hs
  exact DirectImageRepresentative.formula R X f (constantPlus R X) (constantPlus R Y)
    (constantToDerivedDirectImage R f) (lift R f).hom (Homotopy.ofEq hs.symm) n


end ContinuousInjectiveLift

namespace CoefficientGlobalPushforward

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S)

private theorem sections_hom (Z : TopCat.{0}) (A : ModuleSheaf S Z) :
    (restrictGlobalSectionsIso Z σ).hom.app A =
      (globalSectionsWholeIso Z R).hom.app ((restrict Z σ).obj A) ≫
        (ModuleCat.restrictScalars σ).map ((globalSectionsWholeIso Z S).inv.app A) := by
  change (globalSectionsWholeIso Z R).hom.app ((restrict Z σ).obj A) ≫
      (𝟙 _ ≫ (ModuleCat.restrictScalars σ).map ((globalSectionsWholeIso Z S).inv.app A)) = _
  rw [Category.id_comp]

private theorem sheaf {Y X : TopCat.{0}} (f : Y ⟶ X) (A : ModuleSheaf S Y) :
    (globalPushforwardIso R f ((restrict Y σ).obj A)).hom ≫ (restrictGlobalSectionsIso Y σ).hom.app A =
      (restrictGlobalSectionsIso X σ).hom.app ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj A) ≫
        (ModuleCat.restrictScalars σ).map (globalPushforwardIso S f A).hom := by
  let U := ModuleCat.restrictScalars σ
  let RX := globalSectionsWholeIso X R
  let RY := globalSectionsWholeIso Y R
  let SX := globalSectionsWholeIso X S
  let SY := globalSectionsWholeIso Y S
  rw [sections_hom,sections_hom]
  let B := (TopCat.Sheaf.pushforward (ModuleCat S) f).obj A
  let RA := (restrict Y σ).obj A
  let RB := (restrict X σ).obj B
  change (RX.hom.app RB ≫ RY.inv.app RA) ≫ (RY.hom.app RA ≫ U.map (SY.inv.app A)) =
    (RX.hom.app RB ≫ U.map (SX.inv.app B)) ≫ U.map (SX.hom.app B ≫ SY.inv.app A)
  simp only [CategoryTheory.Functor.map_comp,Category.assoc,Iso.inv_hom_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc,Iso.inv_hom_id_app]
  change RX.hom.app RB ≫ U.map (SY.inv.app A) =
    RX.hom.app RB ≫ U.map (𝟙 ((wholeSections Y S).obj A)) ≫ U.map (SY.inv.app A)
  erw [CategoryTheory.Functor.map_id,Category.id_comp]

private theorem complex {Y X : TopCat.{0}} (f : Y ⟶ X) (C : CochainComplex (ModuleSheaf S Y) ℤ) :
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
        (CoefficientDirectImage.complexIso σ f C).hom ≫
      (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj C)).hom ≫
      (CoefficientDirectImage.globalSectionsIso σ Y C).hom =
    (CoefficientDirectImage.globalSectionsIso σ X (directImageComplex S f C)).hom ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (globalPushforwardComplexIso S f C).hom := by
  apply HomologicalComplex.hom_ext
  intro n
  change (nativeGlobalSections R X).map (𝟙 _) ≫
      (globalPushforwardIso R f ((restrict Y σ).obj (C.X n))).hom ≫
      (restrictGlobalSectionsIso Y σ).hom.app (C.X n) =
    (restrictGlobalSectionsIso X σ).hom.app ((TopCat.Sheaf.pushforward (ModuleCat S) f).obj (C.X n)) ≫
      (ModuleCat.restrictScalars σ).map (globalPushforwardIso S f (C.X n)).hom
  rw [CategoryTheory.Functor.map_id,Category.id_comp]
  exact sheaf σ f (C.X n)


end CoefficientGlobalPushforward

namespace CoefficientPullbackCube

open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)

private def aug (K : Type) [CommRing K] (Z : TopCat.{0}) :=
  (NativeStrictReplacementComparison.augmentation K Z (constantPlus K Z)).hom

private def constantMap (Z : TopCat.{0}) : constantPlus R Z ⟶ restrictPlus Z σ (constantPlus S Z) :=
  ObjectProperty.homMk (constantCoefficientComplex Z σ)

private def coefficient (Z : TopCat.{0}) :=
  CoefficientInjectiveLift.lift Z σ hσ (constantPlus R Z) (constantPlus S Z) (constantMap σ Z)

private theorem coefficient_square (Z : TopCat.{0}) :
    aug R Z ≫ (coefficient σ hσ Z).hom =
      constantCoefficientComplex Z σ ≫ (restrictComplex Z σ).map (aug S Z) := by
  exact congrArg (fun m => m.hom)
    (CoefficientInjectiveLift.square Z σ hσ (constantPlus R Z) (constantPlus S Z) (constantMap σ Z))

private theorem continuous_square (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) :
    aug K U ≫ (ContinuousInjectiveLift.lift K g).hom =
      Classical.choose (exists_constantDirectImageComplex K g) ≫ directImageComplexMap K g (aug K V) := by
  exact congrArg (fun m => m.hom) (ContinuousInjectiveLift.square K g)

private def left : nativePlusInjectiveComplex R X (constantPlus R X) ⟶
    directImageComplex R f ((restrictComplex Y σ).obj (nativePlusInjectiveComplex S Y (constantPlus S Y))) :=
  (ContinuousInjectiveLift.lift R f).hom ≫ directImageComplexMap R f (coefficient σ hσ Y).hom

private def right : nativePlusInjectiveComplex R X (constantPlus R X) ⟶
    directImageComplex R f ((restrictComplex Y σ).obj (nativePlusInjectiveComplex S Y (constantPlus S Y))) :=
  (coefficient σ hσ X).hom ≫ (restrictComplex X σ).map (ContinuousInjectiveLift.lift S f).hom ≫
    (CoefficientDirectImage.complexIso σ f (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom

private theorem after_source : aug R X ≫ left σ hσ f = aug R X ≫ right σ hσ f := by
  let TX := restrictComplex X σ
  let TY := restrictComplex Y σ
  let wR := Classical.choose (exists_constantDirectImageComplex R f)
  let wS := Classical.choose (exists_constantDirectImageComplex S f)
  let pX := constantCoefficientComplex X σ
  let pY := constantCoefficientComplex Y σ
  let cX := (coefficient σ hσ X).hom
  let cY := (coefficient σ hσ Y).hom
  let jR := (ContinuousInjectiveLift.lift R f).hom
  let jS := (ContinuousInjectiveLift.lift S f).hom
  let e₀ := (CoefficientDirectImage.complexIso σ f (constantComplex S Y)).hom
  let eI := (CoefficientDirectImage.complexIso σ f (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom
  have hcX : aug R X ≫ cX = pX ≫ TX.map (aug S X) := coefficient_square σ hσ X
  have hcY : aug R Y ≫ cY = pY ≫ TY.map (aug S Y) := coefficient_square σ hσ Y
  have hjR : aug R X ≫ jR = wR ≫ directImageComplexMap R f (aug R Y) := continuous_square R f
  have hjS : aug S X ≫ jS = wS ≫ directImageComplexMap S f (aug S Y) := continuous_square S f
  have hn := CoefficientDirectImage.map_naturality σ f (aug S Y)
  change TX.map (directImageComplexMap S f (aug S Y)) ≫ eI =
    e₀ ≫ directImageComplexMap R f (TY.map (aug S Y)) at hn
  change aug R X ≫ (jR ≫ directImageComplexMap R f cY) = aug R X ≫ (cX ≫ TX.map jS ≫ eI)
  calc
   _ = (wR ≫ directImageComplexMap R f (aug R Y)) ≫ directImageComplexMap R f cY := by
     rw [← Category.assoc,hjR]
   _ = wR ≫ directImageComplexMap R f (aug R Y ≫ cY) := by
     rw [Category.assoc,← DirectImageComposition.map_comp]
   _ = wR ≫ directImageComplexMap R f (pY ≫ TY.map (aug S Y)) :=
     congrArg (fun m => wR ≫ directImageComplexMap R f m) hcY
   _ = (wR ≫ directImageComplexMap R f pY) ≫ directImageComplexMap R f (TY.map (aug S Y)) := by
     rw [DirectImageComposition.map_comp,Category.assoc]
   _ = (pX ≫ TX.map wS ≫ e₀) ≫ directImageComplexMap R f (TY.map (aug S Y)) :=
     congrArg (fun m => m ≫ directImageComplexMap R f (TY.map (aug S Y)))
       (ConstantCoefficientPullbackSquare.complex σ f)
   _ = pX ≫ TX.map wS ≫ (TX.map (directImageComplexMap S f (aug S Y)) ≫ eI) := by
     simp only [Category.assoc]
     rw [← hn]
   _ = pX ≫ TX.map (wS ≫ directImageComplexMap S f (aug S Y)) ≫ eI := by
     simp only [CategoryTheory.Functor.map_comp,Category.assoc]
   _ = pX ≫ TX.map (aug S X ≫ jS) ≫ eI := congrArg (fun m => pX ≫ TX.map m ≫ eI) hjS.symm
   _ = (pX ≫ TX.map (aug S X)) ≫ TX.map jS ≫ eI := by
     simp only [CategoryTheory.Functor.map_comp,Category.assoc]
   _ = (aug R X ≫ cX) ≫ TX.map jS ≫ eI := congrArg (fun m => m ≫ TX.map jS ≫ eI) hcX.symm
   _ = _ := by simp only [Category.assoc]

private theorem homotopy : Nonempty (Homotopy (left σ hσ f) (right σ hσ f)) := by
  let J := CoefficientInjectiveLift.restrictedChosen Y σ (constantPlus S Y)
  letI (i : ℤ) : Injective (J.obj.X i) := CoefficientInjectiveLift.restricted_degree Y σ hσ (constantPlus S Y) i
  letI : (directImageComplex R f J.obj).IsKInjective := DirectImageInjectives.complex_kInjective R f J
  letI : (directImageComplex R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).IsKInjective := by
    change (directImageComplex R f J.obj).IsKInjective
    infer_instance
  letI : HasDerivedCategory (ModuleSheaf R X) := HasDerivedCategory.standard _
  letI : QuasiIso (aug R X) := by
    change QuasiIso (NativeStrictReplacementComparison.augmentation R X (constantPlus R X)).hom
    infer_instance
  exact KInjectiveLift.homotopy_unique (aug R X) (left σ hσ f) (right σ hσ f)
    (Homotopy.ofEq (after_source σ hσ f))


end CoefficientPullbackCube

namespace CoefficientPullbackSectionsCube

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

private def pull (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) :
    (((nativeGlobalSections K U).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex K U (constantPlus K U))) ⟶
    (((nativeGlobalSections K V).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex K V (constantPlus K V))) :=
  ((nativeGlobalSections K U).mapHomologicalComplex (.up ℤ)).map
      (ContinuousInjectiveLift.lift K g).hom ≫
    (globalPushforwardComplexIso K g (nativePlusInjectiveComplex K V (constantPlus K V))).hom

private def changeMap (Z : TopCat.{0}) :
    (((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex R Z (constantPlus R Z))) ⟶
    (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).obj
      (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj
        (nativePlusInjectiveComplex S Z (constantPlus S Z)))) :=
  ((nativeGlobalSections R Z).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.coefficient σ hσ Z).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Z
      (nativePlusInjectiveComplex S Z (constantPlus S Z))).hom

private theorem left_factor : pull R f ≫ changeMap σ hσ Y =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.left σ hσ f) ≫
    (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Y
      (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom := by
  have hn := DirectImageComposition.globalIso_naturality R f
    (CoefficientPullbackCube.coefficient σ hσ Y).hom
  change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (directImageComplexMap R f (CoefficientPullbackCube.coefficient σ hσ Y).hom) ≫
      (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
        (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom =
    (globalPushforwardComplexIso R f (nativePlusInjectiveComplex R Y (constantPlus R Y))).hom ≫
      ((nativeGlobalSections R Y).mapHomologicalComplex (.up ℤ)).map
        (CoefficientPullbackCube.coefficient σ hσ Y).hom at hn
  simp only [pull,changeMap,CoefficientPullbackCube.left,CategoryTheory.Functor.map_comp,Category.assoc]
  rw [reassoc_of% hn]

private theorem right_factor : changeMap σ hσ X ≫
    ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (pull S f) =
    ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      (CoefficientPullbackCube.right σ hσ f) ≫
    (globalPushforwardComplexIso R f ((restrictComplex Y σ).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom ≫
    (CoefficientDirectImage.globalSectionsIso σ Y
      (nativePlusInjectiveComplex S Y (constantPlus S Y))).hom := by
  have hn := (NatIso.mapHomologicalComplex (restrictGlobalSectionsIso X σ) (.up ℤ)).hom.naturality
    (ContinuousInjectiveLift.lift S f).hom
  change ((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map
      ((restrictComplex X σ).map (ContinuousInjectiveLift.lift S f).hom) ≫
      (CoefficientDirectImage.globalSectionsIso σ X
        (directImageComplex S f (nativePlusInjectiveComplex S Y (constantPlus S Y)))).hom =
    (CoefficientDirectImage.globalSectionsIso σ X
      (nativePlusInjectiveComplex S X (constantPlus S X))).hom ≫
      ((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).map
          (ContinuousInjectiveLift.lift S f).hom) at hn
  simp only [pull,changeMap,CoefficientPullbackCube.right,CategoryTheory.Functor.map_comp,Category.assoc]
  rw [CoefficientGlobalPushforward.complex σ f
    (nativePlusInjectiveComplex S Y (constantPlus S Y))]
  rw [reassoc_of% hn]

private theorem homology_square (n : ℤ) :
    homologyMap (pull R f) n ≫ homologyMap (changeMap σ hσ Y) n =
    homologyMap (changeMap σ hσ X) n ≫
      homologyMap (((ModuleCat.restrictScalars σ).mapHomologicalComplex (.up ℤ)).map (pull S f)) n := by
  letI : (nativeGlobalSections R X).Additive := Functor.additive_of_preserves_binary_products _
  have hh := ((nativeGlobalSections R X).mapHomotopy
    (CoefficientPullbackCube.homotopy σ hσ f).some).homologyMap_eq n
  rw [← homologyMap_comp,← homologyMap_comp,left_factor,right_factor]
  simp only [homologyMap_comp]
  rw [hh]

private theorem mapped_homology_square (n : ℤ) :
    homologyMap (pull R f) n ≫ homologyMap (changeMap σ hσ Y) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S Y).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S Y (constantPlus S Y))) n).hom =
    homologyMap (changeMap σ hσ X) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S X (constantPlus S X))) n).hom ≫
      (ModuleCat.restrictScalars σ).map (homologyMap (pull S f) n) := by
  rw [← Category.assoc,homology_square,Category.assoc]
  rw [mappedCohomologyIso_naturality]


end CoefficientPullbackSectionsCube

namespace OrdinaryCoefficientPullbackNaturality

open MixedHodge MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (hσ : σ.Flat)
    {Y X : TopCat.{0}} (f : Y ⟶ X)
local instance : (ModuleCat.restrictScalars.{0,0,0} σ).PreservesHomology :=
  ((Functor.exact_tfae (ModuleCat.restrictScalars σ)).out 3 2).mp
    (show PreservesFiniteLimits (ModuleCat.restrictScalars σ) ∧
      PreservesFiniteColimits (ModuleCat.restrictScalars σ) from ⟨inferInstance,inferInstance⟩)

private def adjoint (Z : TopCat.{0}) (n : ℤ) :=
  ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
    (ordinaryCoefficientComparison Z σ hσ n)

private theorem coefficient_computed (Z : TopCat.{0}) (n : ℤ) :
    adjoint σ hσ Z n ≫
      (ModuleCat.restrictScalars σ).map (nativeHypercohomologyComputedIso S Z (constantPlus S Z) n).hom =
    (nativeHypercohomologyComputedIso R Z (constantPlus R Z) n).hom ≫
      homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ Z) n ≫
      (mappedCohomologyIso (ModuleCat.restrictScalars σ)
        (((nativeGlobalSections S Z).mapHomologicalComplex (.up ℤ)).obj
          (nativePlusInjectiveComplex S Z (constantPlus S Z))) n).hom := by
  have h := CoefficientComputationNormalization.normalized Z σ hσ
    (constantPlus R Z) (constantPlus S Z) (CoefficientPullbackCube.constantMap σ Z) n
  simpa only [adjoint,ordinaryCoefficientComparison,CoefficientPullbackSectionsCube.changeMap,
    homologyMap_comp,Category.assoc] using! h

private theorem pull_computed (K : Type) [CommRing K] {V U : TopCat.{0}} (g : V ⟶ U) (n : ℤ) :
    ordinaryContinuousPullback K g n ≫
      (nativeHypercohomologyComputedIso K V (constantPlus K V) n).hom =
    (nativeHypercohomologyComputedIso K U (constantPlus K U) n).hom ≫
      homologyMap (CoefficientPullbackSectionsCube.pull K g) n := by
  rw [ContinuousInjectiveLift.formula]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,CoefficientPullbackSectionsCube.pull]

private theorem adjoint_naturality (n : ℤ) :
    ordinaryContinuousPullback R f n ≫ adjoint σ hσ Y n =
      adjoint σ hσ X n ≫ (ModuleCat.restrictScalars σ).map (ordinaryContinuousPullback S f n) := by
  let U := ModuleCat.restrictScalars σ
  let PR := ordinaryContinuousPullback R f n
  let PS := ordinaryContinuousPullback S f n
  let aX := adjoint σ hσ X n
  let aY := adjoint σ hσ Y n
  let ERX := nativeHypercohomologyComputedIso R X (constantPlus R X) n
  let ERY := nativeHypercohomologyComputedIso R Y (constantPlus R Y) n
  let ESX := nativeHypercohomologyComputedIso S X (constantPlus S X) n
  let ESY := nativeHypercohomologyComputedIso S Y (constantPlus S Y) n
  let cX := homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ X) n
  let cY := homologyMap (CoefficientPullbackSectionsCube.changeMap σ hσ Y) n
  let pR := homologyMap (CoefficientPullbackSectionsCube.pull R f) n
  let pS := homologyMap (CoefficientPullbackSectionsCube.pull S f) n
  let φX := (mappedCohomologyIso U
    (((nativeGlobalSections S X).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex S X (constantPlus S X))) n).hom
  let φY := (mappedCohomologyIso U
    (((nativeGlobalSections S Y).mapHomologicalComplex (.up ℤ)).obj
      (nativePlusInjectiveComplex S Y (constantPlus S Y))) n).hom
  have hX : aX ≫ U.map ESX.hom = ERX.hom ≫ cX ≫ φX := coefficient_computed σ hσ X n
  have hY : aY ≫ U.map ESY.hom = ERY.hom ≫ cY ≫ φY := coefficient_computed σ hσ Y n
  have hR : PR ≫ ERY.hom = ERX.hom ≫ pR := pull_computed R f n
  have hS : U.map PS ≫ U.map ESY.hom = U.map ESX.hom ≫ U.map pS := by
    simpa only [CategoryTheory.Functor.map_comp] using congrArg (fun m => U.map m) (pull_computed S f n)
  have hc : pR ≫ cY ≫ φY = cX ≫ φX ≫ U.map pS :=
    CoefficientPullbackSectionsCube.mapped_homology_square σ hσ f n
  change PR ≫ aY = aX ≫ U.map PS
  apply (cancel_mono (U.map ESY.hom)).mp
  calc
    (PR ≫ aY) ≫ U.map ESY.hom = PR ≫ (aY ≫ U.map ESY.hom) := Category.assoc _ _ _
    _ = PR ≫ (ERY.hom ≫ cY ≫ φY) := congrArg (fun m => PR ≫ m) hY
    _ = (ERX.hom ≫ pR) ≫ cY ≫ φY := by rw [← Category.assoc PR,hR]
    _ = ERX.hom ≫ (cX ≫ φX ≫ U.map pS) := by simp only [Category.assoc]; rw [hc]
    _ = (aX ≫ U.map ESX.hom) ≫ U.map pS := by rw [hX]; simp only [Category.assoc]
    _ = aX ≫ (U.map PS ≫ U.map ESY.hom) := by rw [hS]; simp only [Category.assoc]
    _ = (aX ≫ U.map PS) ≫ U.map ESY.hom := (Category.assoc _ _ _).symm

private theorem naturality (n : ℤ) :
    (ModuleCat.extendScalars σ).map (ordinaryContinuousPullback R f n) ≫
      ordinaryCoefficientComparison Y σ hσ n =
    ordinaryCoefficientComparison X σ hσ n ≫ ordinaryContinuousPullback S f n := by
  apply ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right]
  exact adjoint_naturality σ hσ f n


end OrdinaryCoefficientPullbackNaturality

/-- The actual canonical continuous pullback, constructed below both original
coefficient and topological modules to keep their proofs free of import cycles. -/
def pullback (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X) (n : ℤ) :
    ordinaryCohomology R X n ⟶ ordinaryCohomology R Y n :=
  ordinaryContinuousPullback R f n

def sheafUnit (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X) :
    constantSheaf R X ⟶ (TopCat.Sheaf.pushforward (ModuleCat R) f).obj (constantSheaf R Y) :=
  constantDirectImageUnit R f

theorem sheafUnit_section (R : Type) [CommRing R] {Y X : TopCat}
    (f : Y ⟶ X) (V : Opens X) (r : R) :
    ((sheafUnit R f).hom.app (op V)).hom (((constantSectionUnit R X).app (op V)).hom r) =
      (((constantSectionUnit R Y).app (op (Opens.comap f.hom V))).hom r) :=
  (Classical.choose_spec (exists_constantDirectImageUnit R f)).1 V r

def complexUnit (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X) :
    constantComplex R X ⟶ directImageComplex R f (constantComplex R Y) :=
  Classical.choose (exists_constantDirectImageComplex R f)

theorem complexUnit_zero (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X) :
    (complexUnit R f).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R X)).hom ≫
        sheafUnit R f ≫ (TopCat.Sheaf.pushforward (ModuleCat R) f).map
          (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf R Y)).inv :=
  (Classical.choose_spec (exists_constantDirectImageComplex R f)).1

theorem alternative_formula (R : Type) [CommRing R] {Y X : TopCat} (f : Y ⟶ X)
    (JX : CochainComplex.Plus (ModuleSheaf R X)) (JY : CochainComplex.Plus (ModuleSheaf R Y))
    [JX.obj.IsKInjective] [JY.obj.IsKInjective] [∀ i : ℤ, Injective (JY.obj.X i)]
    (uX : constantPlus R X ⟶ JX) (uY : constantPlus R Y ⟶ JY)
    [QuasiIso uX.hom] [QuasiIso uY.hom]
    (g : JX.obj ⟶ directImageComplex R f JY.obj)
    (square : complexUnit R f ≫ directImageComplexMap R f uY.hom = uX.hom ≫ g) (n : ℤ) :
    pullback R f n ≫ (nativeHypercohomologyAnyReplacementIso R Y (constantPlus R Y) JY.obj uY.hom n).hom =
      (nativeHypercohomologyAnyReplacementIso R X (constantPlus R X) JX.obj uX.hom n).hom ≫
        homologyMap (((nativeGlobalSections R X).mapHomologicalComplex (.up ℤ)).map g) n ≫
        homologyMap (globalPushforwardComplexIso R f JY.obj).hom n := by
  let c := (NativeStrictReplacementNormalization.comparison R Y (constantPlus R Y) JY uY).hom
  have hc := congrArg (fun m => m.hom)
    (NativeStrictReplacementNormalization.augmentation_comp R Y (constantPlus R Y) JY uY)
  change injectiveAugmentation R Y (constantPlus R Y) ≫ c = uY.hom at hc
  have ht : (constantToDerivedDirectImage R f).hom ≫
      (DirectImageAlternativeReplacement.targetArrow R f (constantPlus R Y) JY uY).hom =
      complexUnit R f ≫ directImageComplexMap R f uY.hom := by
    change (complexUnit R f ≫ directImageComplexMap R f (injectiveAugmentation R Y (constantPlus R Y))) ≫
      directImageComplexMap R f c = _
    rw [Category.assoc,← DirectImageComposition.map_comp,hc]
  exact DirectImageAlternativeReplacement.formula R f (constantPlus R X) (constantPlus R Y)
    JX JY uX uY (constantToDerivedDirectImage R f) g (ht.trans square) n

theorem coefficient_naturality {R S : Type} [CommRing R] [CommRing S]
    (σ : R →+* S) (hσ : σ.Flat) {Y X : TopCat} (f : Y ⟶ X) (n : ℤ) :
    (ModuleCat.extendScalars σ).map (pullback R f n) ≫ ordinaryCoefficientComparison Y σ hσ n =
      ordinaryCoefficientComparison X σ hσ n ≫ pullback S f n :=
  OrdinaryCoefficientPullbackNaturality.naturality σ hσ f n

theorem adjoint_naturality {R S : Type} [CommRing R] [CommRing S]
    (σ : R →+* S) (hσ : σ.Flat) {Y X : TopCat} (f : Y ⟶ X) (n : ℤ) :
    pullback R f n ≫ ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _)
        (ordinaryCoefficientComparison Y σ hσ n) =
      ((ModuleCat.extendRestrictScalarsAdj σ).homEquiv _ _) (ordinaryCoefficientComparison X σ hσ n) ≫
        (ModuleCat.restrictScalars σ).map (pullback S f n) :=
  OrdinaryCoefficientPullbackNaturality.adjoint_naturality σ hσ f n

end CodexAIGC.CoefficientContinuousCore
