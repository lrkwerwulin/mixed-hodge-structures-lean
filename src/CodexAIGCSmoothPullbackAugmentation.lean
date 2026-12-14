import CodexAIGCSmoothPullbackSheaf
import CodexAIGCCoefficientContinuousCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open scoped Manifold ContDiff
namespace CodexAIGC.SmoothPullbackAugmentation
open MixedHodge MixedHodge.PetersSteenbrink.Ch04 MixedHodge.ManifoldDifferentialForms
open MixedHodge.NativeModuleSheaves
variable {X Y : AnalyticManifold} (f : X.space ⟶ Y.space) (hf : IsHolomorphicMap X Y f)

theorem constant (V : Opens Y.space) (r : ℂ) :
    SmoothPullbackSheaf.linear f hf V 0 (((constantSmoothZero Y).app (op V)).hom r) =
      (((constantSmoothZero X).app (op (Opens.comap f.hom V))).hom r) := by
  letI := atlasChartedSpace X
  letI := atlasRealManifold X
  letI := atlasChartedSpace Y
  letI := atlasRealManifold Y
  have hX (y : Opens.comap f.hom V)
      (w : Fin 0 → TangentSpace (𝓘(ℝ, Coordinates X)) y) :
      smoothZeroForm X (Opens.comap f.hom V) (fun _ => r) contMDiff_const y w = r := by
    have hw : w = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    rw [hw]
    exact Classical.choose_spec (exists_smoothZeroForm X (Opens.comap f.hom V) (fun _ => r) contMDiff_const) y
  have hY (y : V) (w : Fin 0 → TangentSpace (𝓘(ℝ, Coordinates Y)) y) :
      smoothZeroForm Y V (fun _ => r) contMDiff_const y w = r := by
    have hw : w = (fun i : Fin 0 => Fin.elim0 i) := Subsingleton.elim _ _
    rw [hw]
    exact Classical.choose_spec (exists_smoothZeroForm Y V (fun _ => r) contMDiff_const) y
  apply ContMDiffSection.ext
  intro y
  ext w
  change complexPullback (𝓘(ℝ, Coordinates X)) (𝓘(ℝ, Coordinates Y))
      (fun x : Opens.comap f.hom V => (⟨f x.val,x.property⟩ : V)) _
      (smoothZeroForm Y V (fun _ => r) contMDiff_const) y w =
    smoothZeroForm X (Opens.comap f.hom V) (fun _ => r) contMDiff_const y w
  rw [complexPullback_apply,hY,hX]

private theorem zero_unit (Z : AnalyticManifold) :
    constantSectionUnit ℂ Z.space ≫ (constantSmoothSheafZero Z).hom =
      constantSmoothZero Z ≫ SmoothPullbackSheaf.unit Z 0 := by
  exact ((sheafificationAdjunction (Opens.grothendieckTopology Z.space) (ModuleCat ℂ)).unit.naturality
    (constantSmoothZero Z)).symm

theorem sheaf :
    CoefficientContinuousCore.sheafUnit ℂ f ≫
      (TopCat.Sheaf.pushforward (ModuleCat ℂ) f).map (constantSmoothSheafZero X) =
    constantSmoothSheafZero Y ≫ SmoothPullbackSheaf.sheafMap f hf 0 := by
  apply NormalizedConstantComposition.map_ext ℂ Y.space
  intro V r
  have hcX := ConcreteCategory.congr_hom
    (NatTrans.congr_app (zero_unit X) (op (Opens.comap f.hom V))) r
  have hcY := ConcreteCategory.congr_hom (NatTrans.congr_app (zero_unit Y) (op V)) r
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (SmoothPullbackSheaf.unit_formula f hf 0) (op V))
      (((constantSmoothZero Y).app (op V)).hom r)
  change ((constantSmoothSheafZero X).hom.app (op (Opens.comap f.hom V))).hom
    (((constantSectionUnit ℂ X.space).app (op (Opens.comap f.hom V))).hom r) =
      ((SmoothPullbackSheaf.unit X 0).app (op (Opens.comap f.hom V))).hom
        (((constantSmoothZero X).app (op (Opens.comap f.hom V))).hom r) at hcX
  change ((constantSmoothSheafZero Y).hom.app (op V)).hom
    (((constantSectionUnit ℂ Y.space).app (op V)).hom r) =
      ((SmoothPullbackSheaf.unit Y 0).app (op V)).hom
        (((constantSmoothZero Y).app (op V)).hom r) at hcY
  change ((SmoothPullbackSheaf.sheafMap f hf 0).hom.app (op V)).hom
      (((SmoothPullbackSheaf.unit Y 0).app (op V)).hom (((constantSmoothZero Y).app (op V)).hom r)) =
    ((SmoothPullbackSheaf.unit X 0).app (op (Opens.comap f.hom V))).hom
      (SmoothPullbackSheaf.linear f hf V 0 (((constantSmoothZero Y).app (op V)).hom r)) at hs
  change ((constantSmoothSheafZero X).hom.app (op (Opens.comap f.hom V))).hom
      (((CoefficientContinuousCore.sheafUnit ℂ f).hom.app (op V)).hom
        (((constantSectionUnit ℂ Y.space).app (op V)).hom r)) =
    ((SmoothPullbackSheaf.sheafMap f hf 0).hom.app (op V)).hom
      (((constantSmoothSheafZero Y).hom.app (op V)).hom (((constantSectionUnit ℂ Y.space).app (op V)).hom r))
  rw [CoefficientContinuousCore.sheafUnit_section,hcX,hcY,hs,constant]

theorem complex :
    CoefficientContinuousCore.complexUnit ℂ f ≫ directImageComplexMap ℂ f (constantSmoothAugmentation X) =
      constantSmoothAugmentation Y ≫ SmoothPullbackSheaf.map f hf := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : n=0
  · subst n
    let P := TopCat.Sheaf.pushforward (ModuleCat ℂ) f
    let rX := singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ X.space)
    let rY := singleObjXSelf (.up ℤ) 0 (constantSheaf ℂ Y.space)
    let sX := (smoothSheafDRNat X).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    let sY := (smoothSheafDRNat Y).extendXIso ComplexShape.embeddingUpNat
      (show ComplexShape.embeddingUpNat.f 0 = (0 : ℤ) from rfl)
    have hm : (SmoothPullbackSheaf.map f hf).f (0 : ℤ) =
        sY.hom ≫ SmoothPullbackSheaf.sheafMap f hf 0 ≫ P.map sX.inv :=
      SmoothPullbackSheaf.map_f f hf 0
    have haX := (Classical.choose_spec (exists_constantSmoothAugmentation X)).1
    have haY := (Classical.choose_spec (exists_constantSmoothAugmentation Y)).1
    change (constantSmoothAugmentation X).f 0 = _ at haX
    change (constantSmoothAugmentation Y).f 0 = _ at haY
    change (CoefficientContinuousCore.complexUnit ℂ f).f 0 ≫ P.map ((constantSmoothAugmentation X).f 0) =
      (constantSmoothAugmentation Y).f 0 ≫ (SmoothPullbackSheaf.map f hf).f 0
    rw [CoefficientContinuousCore.complexUnit_zero,haX,haY,hm]
    change (rY.hom ≫ CoefficientContinuousCore.sheafUnit ℂ f ≫ P.map rX.inv) ≫
      P.map (rX.hom ≫ constantSmoothSheafZero X ≫ sX.inv) =
      (rY.hom ≫ constantSmoothSheafZero Y ≫ sY.inv) ≫
        (sY.hom ≫ SmoothPullbackSheaf.sheafMap f hf 0 ≫ P.map sX.inv)
    have hc : P.map rX.inv ≫ P.map rX.hom = 𝟙 _ := by
      rw [← P.map_comp,rX.inv_hom_id,CategoryTheory.Functor.map_id]
    simp only [CategoryTheory.Functor.map_comp,Category.assoc]
    rw [reassoc_of% hc,sY.inv_hom_id_assoc,reassoc_of% (sheaf f hf)]
  · exact (isZero_single_obj_X (.up ℤ) 0 (constantSheaf ℂ Y.space) n hn).eq_of_src _ _

end CodexAIGC.SmoothPullbackAugmentation
