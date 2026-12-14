import CodexAIGCRingCochainSheafCoefficient
import CodexAIGCRingOrdinaryContinuousComparison
import CodexAIGCRingExtendToFunctorMap
import CodexAIGCNativeFlatHypercohomologyRestrictionNaturality

/-! Passage to bounded-below sheaf complexes retains the actual constant
augmentation and its coefficient change. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace CodexAIGC.RingCochainCoefficient

open CategoryTheory HomologicalComplex
open MixedHodge.ContinuousSingular MixedHodge.NativeModuleSheaves
open MixedHodge.NativeSheafCoefficients MixedHodge.PetersSteenbrink.Ch04

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
variable (M : Type) [TopologicalSpace M]

private abbrev T := TopCat.of M
private abbrev e := ComplexShape.embeddingUpNat

local instance : (restrict (T M) f).PreservesZeroMorphisms := by
  letI : (restrict (T M) f).Additive := restrict_additive (T M) f
  infer_instance

def cochainPlus (A : Type) [CommRing A] : CochainComplex.Plus (ModuleSheaf A (T M)) :=
  ⟨(continuousCochainSheafComplex A M).extend e, ⟨0, inferInstance⟩⟩

def coefficientPlus : cochainPlus M R ⟶ restrictPlus (T M) f (cochainPlus M S) :=
  ⟨CodexAIGC.RingExtendToFunctorMap.map (restrict (T M) f)
    (continuousCochainSheafComplex S M) e (sheafMap f M)⟩

private abbrev constSingleIso (A : Type) [CommRing A] :=
  HomologicalComplex.extendSingleIso e (constantSheaf A (T M)) (0 : ℕ) (0 : ℤ) rfl

def augmentationPlus (A : Type) [CommRing A] : constantPlus A (T M) ⟶ cochainPlus M A :=
  ⟨(constSingleIso M A).inv ≫ extendMap (continuousConstantSheafAugmentation A M) e⟩

theorem augmentationPlus_quasiIso (A : Type) [CommRing A] (hLC : LocallyContractibleSpace M) :
    QuasiIso (augmentationPlus M A).hom := by
  letI : QuasiIso (continuousConstantSheafAugmentation A M) :=
    continuousConstantSheafAugmentation_quasiIso A hLC
  change QuasiIso ((constSingleIso M A).inv ≫ extendMap (continuousConstantSheafAugmentation A M) e)
  infer_instance

private abbrev s (A : Type) [CommRing A] :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (constantSheaf A (T M))

private abbrev x (A : Type) [CommRing A] :=
  (continuousCochainSheafComplex A M).extendXIso e (i := 0) (i' := (0 : ℤ)) rfl

theorem augmentationPlus_f_zero (A : Type) [CommRing A] :
    (augmentationPlus M A).hom.f 0 =
      (s M A).hom ≫ continuousConstantSheafAugmentationZero A M ≫ (x M A).inv := by
  change ((constSingleIso M A).inv ≫ extendMap (continuousConstantSheafAugmentation A M) e).f 0 = _
  rw [HomologicalComplex.comp_f,
    HomologicalComplex.extendSingleIso_inv_f e (constantSheaf A (T M)) (0 : ℕ) (0 : ℤ) rfl,
    HomologicalComplex.extendMap_f _ _ (show e.f 0 = (0 : ℤ) from rfl)]
  simp only [Category.assoc]
  unfold continuousConstantSheafAugmentation
  rw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  simp [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    CochainComplex.single₀]
  let z := ((HomologicalComplex.single (ModuleSheaf A (T M)) (.up ℕ) 0).obj
    (constantSheaf A (T M))).extendXIso e (show e.f 0 = (0 : ℤ) from rfl)
  change z.inv ≫ z.hom ≫ continuousConstantSheafAugmentationZero A M ≫ (x M A).inv =
    continuousConstantSheafAugmentationZero A M ≫ (x M A).inv
  exact z.inv_hom_id_assoc _

theorem augmentedCoefficient_square :
    augmentationPlus M R ≫ coefficientPlus f M =
      (⟨constantCoefficientComplex (T M) f⟩ : constantPlus R (T M) ⟶
        restrictPlus (T M) f (constantPlus S (T M))) ≫
      restrictPlusMap (T M) f (augmentationPlus M S) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = 0
  · subst i
    let F := restrict (T M) f
    have hc : (coefficientPlus f M).hom.f 0 =
        (x M R).hom ≫ sheafDegree f M 0 ≫ F.map (x M S).inv :=
      CodexAIGC.RingExtendToFunctorMap.map_f F (continuousCochainSheafComplex S M) e (sheafMap f M) 0
    have hq : (constantCoefficientComplex (T M) f).f 0 =
        (s M R).hom ≫ constantCoefficient (T M) f ≫ F.map (s M S).inv :=
      (Classical.choose_spec (exists_constantCoefficientComplex (T M) f)).1
    change (augmentationPlus M R).hom.f 0 ≫ (coefficientPlus f M).hom.f 0 =
      (constantCoefficientComplex (T M) f).f 0 ≫ F.map ((augmentationPlus M S).hom.f 0)
    rw [augmentationPlus_f_zero, augmentationPlus_f_zero, hc, hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
    have hs : F.map (s M S).inv ≫ F.map (s M S).hom = 𝟙 _ := by
      rw [← F.map_comp, Iso.inv_hom_id, F.map_id]
    rw [reassoc_of% hs, reassoc_of% (constantSheaf_square f M)]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (constantSheaf R (T M)) i h).eq_of_src _ _

/-- Scalar change on hypercohomology using the actual singular sheaf complexes. -/
def cochainSheafMate (hf : f.Flat) (n : ℤ) :=
  sourceLinearSheafHypercohomologyMate (T M) f hf
    (.direct (coefficientPlus f M)) n

/-- The ordinary constant-sheaf coefficient map computes the same map on
the singular resolutions by the actual augmentation square. -/
theorem ordinaryCoefficient_augmented_square (hf : f.Flat) (n : ℤ) :
    (ModuleCat.extendScalars f).map ((hypercohomologyComparisonFunctor (T M) R n).map
        (augmentationPlus M R)) ≫ cochainSheafMate f M hf n =
    ordinaryCoefficientComparison (T M) f hf n ≫
      (hypercohomologyComparisonFunctor (T M) S n).map (augmentationPlus M S) := by
  let H := hypercohomologyComparisonFunctor (T M) R n
  let K := hypercohomologyComparisonFunctor (T M) S n
  let a := augmentationPlus M R
  let b := augmentationPlus M S
  let u : constantPlus R (T M) ⟶ restrictPlus (T M) f (constantPlus S (T M)) :=
    ⟨constantCoefficientComplex (T M) f⟩
  let v := coefficientPlus f M
  let e := (flatRestrictHypercohomologyIso (T M) f hf (constantPlus S (T M)) n).hom
  let e' := (flatRestrictHypercohomologyIso (T M) f hf (cochainPlus M S) n).hom
  have h := flatRestrictHypercohomologyIso_naturality (T M) f hf b n
  change H.map (restrictPlusMap (T M) f b) ≫ e' =
    e ≫ (ModuleCat.restrictScalars f).map (K.map b) at h
  have hs : H.map a ≫ (H.map v ≫ e') =
      (H.map u ≫ e) ≫ (ModuleCat.restrictScalars f).map (K.map b) := by
    rw [Category.assoc, ← h, ← Category.assoc, ← Category.assoc,
      ← H.map_comp, ← H.map_comp, augmentedCoefficient_square]
  unfold cochainSheafMate ordinaryCoefficientComparison sourceLinearSheafHypercohomologyMate
  simp only [MixedHodge.Comparison.PseudoMorphism.realize_direct]
  exact (ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_right_square
    (H.map a) (H.map v ≫ e') (H.map u ≫ e) (K.map b) hs

theorem ordinaryCoefficient_isIso_iff_cochainSheafMate
    (hf : f.Flat) (hLC : LocallyContractibleSpace M) (n : ℤ) :
    IsIso (ordinaryCoefficientComparison (T M) f hf n) ↔ IsIso (cochainSheafMate f M hf n) := by
  let a := (hypercohomologyComparisonFunctor (T M) R n).map (augmentationPlus M R)
  let b := (hypercohomologyComparisonFunctor (T M) S n).map (augmentationPlus M S)
  let d := (ModuleCat.extendScalars f).map a
  letI : IsIso a := hypercohomologyComparisonFunctor_inverts (T M) R n
    (augmentationPlus M R) (augmentationPlus_quasiIso M R hLC)
  letI : IsIso b := hypercohomologyComparisonFunctor_inverts (T M) S n
    (augmentationPlus M S) (augmentationPlus_quasiIso M S hLC)
  have h := ordinaryCoefficient_augmented_square f M hf n
  change d ≫ cochainSheafMate f M hf n = ordinaryCoefficientComparison (T M) f hf n ≫ b at h
  have hc : IsIso (ordinaryCoefficientComparison (T M) f hf n ≫ b) ↔
      IsIso (cochainSheafMate f M hf n) := by
    rw [← h]
    exact isIso_comp_left_iff d _
  exact (isIso_comp_right_iff (ordinaryCoefficientComparison (T M) f hf n) b).symm.trans hc


theorem coefficientPlus_f (n : ℕ) :
    (coefficientPlus f M).hom.f (n : ℤ) =
      ((continuousCochainSheafComplex R M).extendXIso e rfl).hom ≫
        sheafDegree f M n ≫
          (restrict (T M) f).map ((continuousCochainSheafComplex S M).extendXIso e rfl).inv :=
  CodexAIGC.RingExtendToFunctorMap.map_f _ _ _ _ n

theorem augmentationPlus_eq_ordinary (A : Type) [CommRing A] :
    augmentationPlus M A = MixedHodge.RingContinuousSingular.ordinaryAugmentation A (M := M) := rfl

end CodexAIGC.RingCochainCoefficient

#print axioms CodexAIGC.RingCochainCoefficient.augmentationPlus_quasiIso
#print axioms CodexAIGC.RingCochainCoefficient.augmentedCoefficient_square

#print axioms CodexAIGC.RingCochainCoefficient.ordinaryCoefficient_isIso_iff_cochainSheafMate

#print axioms CodexAIGC.RingCochainCoefficient.coefficientPlus_f
#print axioms CodexAIGC.RingCochainCoefficient.augmentationPlus_eq_ordinary

#print axioms CodexAIGC.RingCochainCoefficient.ordinaryCoefficient_augmented_square
