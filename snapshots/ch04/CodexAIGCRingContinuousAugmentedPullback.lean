import CodexAIGCRingContinuousAugmentationPullback
import CodexAIGCRingOrdinaryContinuousComparison
import CodexAIGCRingExtendToFunctorMap
import CodexAIGCDirectImageCochainFunctor

/-! Integer zero-extension of the actual continuous sheaf pullback, with
the actual chapter constant-complex augmentation square. The proof uses
the selected zero-extension comparison and its component normalization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

namespace CodexAIGC.MixedHodge.RingContinuousSingular
open ContinuousSingular NativeModuleSheaves PetersSteenbrink.Ch04
variable (R : Type) [CommRing R] {X Y : TopCat.{0}} (f : X ⟶ Y)

private abbrev e := ComplexShape.embeddingUpNat
private abbrev F := TopCat.Sheaf.pushforward (ModuleCat.{0} R) f
private abbrev L (T : TopCat.{0}) := continuousCochainSheafComplex R T
private abbrev s (T : TopCat.{0}) :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (PetersSteenbrink.Ch04.constantSheaf R T)
private abbrev x (T : TopCat.{0}) :=
  (L R T).extendXIso e (i := 0) (i' := (0 : ℤ)) rfl

local instance : (F R f).Additive := Functor.additive_of_preserves_binary_products _

def continuousPullbackPlus :
    nativeContinuousSingularSheafBoundedComplex R (M := Y) ⟶
      directImagePlus R f (nativeContinuousSingularSheafBoundedComplex R (M := X)) :=
  ObjectProperty.homMk
    (CodexAIGC.RingExtendToFunctorMap.map (F R f) (L R X) e (continuousPullbackSheafMap R f) ≫
      (CodexAIGC.DirectImageCochainFunctor.nativeIso R f
        (nativeContinuousSingularSheafBoundedComplex R (M := X)).obj).inv)

theorem continuousPullbackPlus_f (n : ℕ) :
    (continuousPullbackPlus R f).hom.f (n : ℤ) =
      ((L R Y).extendXIso e rfl).hom ≫ continuousPullbackSheafDegree R f n ≫
        (F R f).map ((L R X).extendXIso e rfl).inv := by
  change (CodexAIGC.RingExtendToFunctorMap.map (F R f) (L R X) e
    (continuousPullbackSheafMap R f)).f (e.f n) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  simpa only [continuousPullbackSheafMap_f] using
    CodexAIGC.RingExtendToFunctorMap.map_f (F R f) (L R X) e (continuousPullbackSheafMap R f) n

theorem ordinaryAugmentation_f_zero (T : TopCat.{0}) :
    (ordinaryAugmentation R (M := T)).hom.f 0 =
      (s R T).hom ≫ continuousConstantSheafAugmentationZero R T ≫ (x R T).inv := by
  change ((extendSingleIso e (PetersSteenbrink.Ch04.constantSheaf R T) (0 : ℕ) (0 : ℤ) rfl).inv ≫
    extendMap (continuousConstantSheafAugmentation R T) e).f 0 = _
  rw [HomologicalComplex.comp_f,
    HomologicalComplex.extendSingleIso_inv_f e (PetersSteenbrink.Ch04.constantSheaf R T)
      (0 : ℕ) (0 : ℤ) rfl,
    HomologicalComplex.extendMap_f _ _ (show e.f 0 = (0 : ℤ) from rfl)]
  simp only [Category.assoc]
  unfold continuousConstantSheafAugmentation
  rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    CochainComplex.single₀]
  let z := ((HomologicalComplex.single (ModuleSheaf R T) (.up ℕ) 0).obj
    (PetersSteenbrink.Ch04.constantSheaf R T)).extendXIso e
      (show e.f 0 = (0 : ℤ) from rfl)
  change z.inv ≫ z.hom ≫ continuousConstantSheafAugmentationZero R T ≫ (x R T).inv =
    continuousConstantSheafAugmentationZero R T ≫ (x R T).inv
  exact z.inv_hom_id_assoc _

def constantPlusDirectImageMap :
    constantPlus R Y ⟶ directImagePlus R f (constantPlus R X) :=
  ObjectProperty.homMk (Classical.choose (exists_constantDirectImageComplex R f))

def directImageOrdinaryAugmentation :
    directImagePlus R f (constantPlus R X) ⟶
      directImagePlus R f (nativeContinuousSingularSheafBoundedComplex R (M := X)) :=
  ObjectProperty.homMk (directImageComplexMap R f (ordinaryAugmentation R (M := X)).hom)

/-- The whole integer complex square for the existing constant direct-image map. -/
theorem continuousAugmentedPullback_square :
    ordinaryAugmentation R (M := Y) ≫ continuousPullbackPlus R f =
      constantPlusDirectImageMap R f ≫ directImageOrdinaryAugmentation R f := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst i
    have hc : (continuousPullbackPlus R f).hom.f 0 =
        (x R Y).hom ≫ continuousPullbackSheafDegree R f 0 ≫ (F R f).map (x R X).inv :=
      continuousPullbackPlus_f R f 0
    have hq : (Classical.choose (exists_constantDirectImageComplex R f)).f 0 =
        (s R Y).hom ≫ constantDirectImageUnit R f ≫ (F R f).map (s R X).inv :=
      (Classical.choose_spec (exists_constantDirectImageComplex R f)).1
    change (ordinaryAugmentation R (M := Y)).hom.f 0 ≫ (continuousPullbackPlus R f).hom.f 0 =
      (Classical.choose (exists_constantDirectImageComplex R f)).f 0 ≫
        (F R f).map ((ordinaryAugmentation R (M := X)).hom.f 0)
    rw [ordinaryAugmentation_f_zero, ordinaryAugmentation_f_zero, hc, hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    have hs : (F R f).map (s R X).inv ≫ (F R f).map (s R X).hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hs, reassoc_of% (continuousConstantAugmentation_pullback R f)]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
      (PetersSteenbrink.Ch04.constantSheaf R Y) i hi).eq_of_src _ _

end CodexAIGC.MixedHodge.RingContinuousSingular

#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackPlus
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousPullbackPlus_f
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.ordinaryAugmentation_f_zero
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.constantPlusDirectImageMap
#print axioms CodexAIGC.MixedHodge.RingContinuousSingular.continuousAugmentedPullback_square
