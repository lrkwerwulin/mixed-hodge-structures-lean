import CodexAIGCCoefficientDirectImage
import CodexAIGCPetersSteenbrinkCh04TopologicalCohomology
import CodexAIGCPetersSteenbrinkCh04CoefficientCohomology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
namespace CodexAIGC.ConstantCoefficientPullbackSquare
open MixedHodge.NativeModuleSheaves MixedHodge.NativeSheafCoefficients
open MixedHodge.PetersSteenbrink.Ch04
variable {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {Y X : TopCat.{0}} (f : Y ⟶ X)

theorem sheaf :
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

theorem complex :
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

end CodexAIGC.ConstantCoefficientPullbackSquare
